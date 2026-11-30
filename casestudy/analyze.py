"""Stream KIT voltage waveforms and estimate synchronous ten-cycle metrics."""

import base64
import json
import platform
import resource
import sys
import time
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
from itertools import islice
from pathlib import Path
from xml.etree.ElementTree import fromstring

import numpy as np
import scipy
from scipy import fft, signal

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

GRID_SIZE = 5200
CHUNK_SECONDS = 8
FILE_EDGE_GUARD_S = 0.15
CHANNELS = ("La", "Lb", "Lc", "LA", "LB", "LC", "N")
LINES = ("ab", "bc", "ca")
A = np.exp(2j * np.pi / 3)
SEQUENCES = np.array([[1, 1], [A, A**2], [A**2, A]]) / 3
BANDPASS = signal.butter(4, (35, 65), btype="bandpass", fs=25_000, output="sos")
COLUMNS = [
    "offset_s", "duration_s", "frequency_hz", "vuf", "lvur_fund", "lvur_rms",
    "lvur_native_rms", "folded_angle_deg", "positive_sequence_v", "negative_sequence_v",
    *(f"fund_real_{line}_v" for line in LINES),
    *(f"fund_imag_{line}_v" for line in LINES),
    *(f"rms_{line}_v" for line in LINES),
    *(f"thdf_{line}" for line in LINES),
    *(f"nonfund_{line}" for line in LINES),
]
METRIC = {name: i for i, name in enumerate(COLUMNS[1:])}


@dataclass
class Block:
    epoch: float
    rate: float
    pre: float
    next_pre: float
    phase: np.ndarray


def utc(epoch):
    return datetime.fromtimestamp(epoch, timezone.utc).isoformat().replace("+00:00", "Z")


def epoch(text):
    return datetime.fromisoformat(text.replace("ZT", "T")).replace(tzinfo=timezone.utc).timestamp()


def load_blocks(path, qa):
    # The released files contain stray document end tags between complete records.
    record = None
    previous = None
    with path.open("rb") as stream:
        for line in stream:
            tag = line.strip()
            if tag == b"<EDR_RAW_DATA>":
                if record is not None:
                    raise ValueError(f"{path.name}: nested acquisition record")
                record = [line]
                continue
            if record is None:
                qa["outer_close_tags"] += tag == b"</KIT_SCOPE_RAWDATALOG>"
                if tag == b"</EDR_RAW_DATA>" or tag.startswith(b"<data "):
                    raise ValueError(f"{path.name}: unframed waveform")
                continue
            record.append(line)
            if tag != b"</EDR_RAW_DATA>":
                continue
            element = fromstring(b"".join(record))
            record = None
            acq = element.find("acquisition")
            stamp = epoch(element.findtext("sys_datetime"))
            stamp += float(element.findtext("sys_datetime_ms").replace(",", ".")) / 1000
            stamp = round(stamp)
            acq_stamp = epoch(acq.findtext("acq_datetime"))
            acq_stamp += float(acq.findtext("acq_datetime_ms").replace(",", ".")) / 1000
            if stamp != round(acq_stamp) or (previous is not None and stamp != previous.epoch + 1):
                raise ValueError(f"{path.name} {utc(stamp)}: timestamp discontinuity or disagreement")
            signature = {
                "evaluationVersion": "3", "captureType": "44", "samplesPerSecond": "25000",
                "dataRepresentation": "2byte,base64", "byteorder0x12345678": "eFY0Eg==",
                "hardwareAcquisitionError": "0", "PPSstatus": "PPsIntervalOk", "PPSsync": "1",
            }
            if any(acq.findtext(key) != value for key, value in signature.items()):
                raise ValueError(f"{path.name} {utc(stamp)}: unexpected acquisition format or status")
            rate, pre, next_pre = (
                float(acq.findtext(f"PPS_Filter/{tag}"))
                for tag in ("NrOfRealSamples", "PPSpreTriggerSamples", "PPSnextPreTriggerSamples")
            )
            elements = element.findall("data")
            names = tuple(item.attrib["name"] for item in elements)
            numbers = [int(item.attrib["chnr"]) for item in elements]
            units = [item.attrib["unit"] for item in elements]
            sizes = {int(item.attrib["samples"]) for item in elements}
            if names != CHANNELS or numbers != list(range(1, 8)) or units != list("VVVAAAA") or len(sizes) != 1:
                raise ValueError(f"{path.name} {utc(stamp)}: unexpected recorded channels")
            (size,) = sizes
            timing_error = abs(rate + pre - next_pre - size)
            edge_error = abs(pre - previous.next_pre) if previous is not None else 0
            if not 24_999 <= rate <= 25_001 or max(timing_error, edge_error) > 0.01:
                raise ValueError(f"{path.name} {utc(stamp)}: sample timing discontinuity")
            voltage = []
            for item in elements[:3]:
                raw = np.frombuffer(base64.b64decode(item.text, validate=True), dtype="<u2")
                if len(raw) != size or item.attrib["voltageRange"] != "20":
                    raise ValueError(f"{path.name} {utc(stamp)}: unexpected voltage payload")
                qa["voltage_rail_samples"] += int(np.count_nonzero((raw == 0) | (raw == 65535)))
                voltage.append(
                    (raw * (20 / 65536) - float(item.attrib["offset"]))
                    * float(item.attrib["scaleFactor"])
                )
            block = Block(stamp, rate, pre, next_pre, np.column_stack(voltage))
            qa["blocks"] += 1
            qa["samples_per_voltage_channel"] += size
            qa["block_sample_counts"][size] += 1
            qa["min_sampling_hz"] = min(qa["min_sampling_hz"], rate)
            qa["max_sampling_hz"] = max(qa["max_sampling_hz"], rate)
            qa["max_pps_count_residual_samples"] = max(qa["max_pps_count_residual_samples"], timing_error)
            qa["max_pps_boundary_residual_samples"] = max(qa["max_pps_boundary_residual_samples"], edge_error)
            previous = block
            yield block
    if record is not None:
        raise ValueError(f"{path.name}: truncated end record")


def crossings(reference):
    filtered = signal.sosfiltfilt(BANDPASS, reference)
    left = np.flatnonzero((filtered[:-1] < 0) & (filtered[1:] >= 0))
    return left - filtered[left] / (filtered[left + 1] - filtered[left])


def interpolate(samples, x):
    """Four-point local Lagrange interpolation on the original sample index."""
    j = np.floor(x).astype(int)
    d = (x - j)[..., None]
    return (
        -d * (d - 1) * (d - 2) * samples[j - 1] / 6
        + (d + 1) * (d - 1) * (d - 2) * samples[j] / 2
        - (d + 1) * d * (d - 2) * samples[j + 1] / 2
        + (d + 1) * d * (d - 1) * samples[j + 2] / 6
    )


def lvur(magnitudes):
    return np.max(abs(magnitudes / magnitudes.mean(axis=-1, keepdims=True) - 1), axis=-1)


def window_metrics(line, start, end, duration, native_rate):
    x = start[:, None] + (end - start)[:, None] * (np.arange(GRID_SIZE) / GRID_SIZE)
    grid = interpolate(line, x)
    bins = fft.rfft(grid, axis=1) / GRID_SIZE
    phasors = np.sqrt(2) * bins[:, 10, :]
    fundamental = abs(phasors)
    p, q = (phasors @ SEQUENCES).T
    angle = np.rad2deg(abs(np.angle(np.exp(3j * np.angle(q / p))))) / 3

    # Parseval on this same coherent grid, including DC and the Nyquist bin.
    power = abs(bins)**2
    power[:, 1:-1] *= 2
    total = np.sqrt(power.sum(axis=1))
    power[:, 10] = 0
    residual = np.sqrt(power.sum(axis=1)) / fundamental
    frequency = 10 / duration
    harmonic_order = np.arange(2, GRID_SIZE // 20)
    in_band = harmonic_order[None, :] * frequency[:, None] < native_rate / 2
    thdf = np.sqrt((power[:, 10 * harmonic_order] * in_band[..., None]).sum(axis=1)) / fundamental

    # Independently integrate the original samples with fractional edge cells.
    sq = line**2
    integral = np.vstack((np.zeros((1, 3)), np.cumsum(sq, axis=0)))
    edge = np.concatenate((start, end)) + 0.5
    i = np.floor(edge).astype(int)
    raw_int = integral[i] + (edge - i)[:, None] * sq[i]
    low, high = np.split(raw_int, 2)
    native_rms = np.sqrt((high - low) / (end - start)[:, None])

    values = np.column_stack((
        duration, frequency, abs(q) / abs(p), lvur(fundamental), lvur(total), lvur(native_rms),
        angle, abs(p), abs(q), phasors.real, phasors.imag, total, thdf, residual,
    ))
    if not np.isfinite(values).all() or not np.all((abs(p) > abs(q)) & (values[:, METRIC["lvur_fund"]] < 0.5)):
        raise ValueError("Non-finite metric or window outside the conversion theorem's domain")
    return values, phasors, native_rms


def analyze_file(path):
    qa = dict(
        blocks=0, outer_close_tags=0, voltage_rail_samples=0, samples_per_voltage_channel=0,
        block_sample_counts=Counter(), min_sampling_hz=float("inf"), max_sampling_hz=0,
        max_pps_count_residual_samples=0, max_pps_boundary_residual_samples=0,
        cross_block_windows=0, native_fit_windows=0, max_native_fit_vuf_delta=0,
        max_native_fit_lvur_delta=0, max_rms_delta_v=0, max_fundamental_closure_v=0,
        max_phase_vs_line_vuf_delta=0,
    )
    blocks = load_blocks(path, qa)
    pending = np.empty(0)
    windows = []
    preceding = None
    core = list(islice(blocks, CHUNK_SECONDS))
    if not core:
        raise ValueError(f"No records in {path}")
    origin = core[0].epoch
    phase = core[0].phase
    qa["first_block_source_rms_v"] = np.sqrt(np.mean(phase**2, axis=0)).tolist()
    qa["first_block_line_rms_v"] = np.sqrt(np.mean((phase - phase[:, [1, 2, 0]])**2, axis=0)).tolist()
    global_start = 0
    while core:
        following = next(blocks, None)
        group = ([preceding] if preceding is not None else []) + core + ([following] if following is not None else [])
        phase = np.concatenate([block.phase for block in group])
        line = phase - phase[:, [1, 2, 0]]
        edges = np.r_[0, np.cumsum([len(block.phase) for block in group])]
        left = len(preceding.phase) if preceding is not None else 0
        right = edges[-2] if following is not None else edges[-1]
        shift = global_start - left
        new = crossings(line[:, 0])
        # A cubic grid requires samples on both sides. Guards are supplied by
        # real neighboring blocks except at the two outer ends of each file.
        first_usable = left if preceding is not None else 25_000 * FILE_EDGE_GUARD_S
        last_usable = right if following is not None else right - 25_000 * FILE_EDGE_GUARD_S
        new = new[(new >= first_usable) & (new < last_usable)]
        available = np.r_[pending - shift, new]
        cycle_lengths = np.diff(available)
        if np.any((cycle_lengths < 25_000 / 53) | (cycle_lengths > 25_000 / 47)):
            raise ValueError(
                f"{path.name} near {utc(core[0].epoch)}: crossing spacings "
                f"{cycle_lengths.min():.2f}–{cycle_lengths.max():.2f} samples"
            )
        endpoints = available[::10]
        pending = available[(len(endpoints) - 1) * 10:] + shift if len(endpoints) else available
        if len(endpoints) >= 2:
            start, end = endpoints[:-1], endpoints[1:]
            starts, ends = (np.searchsorted(edges, x, side="right") - 1 for x in (start, end))
            rates = np.array([block.rate for block in group])
            offsets = np.array([block.epoch - origin - block.pre / block.rate for block in group])

            def sample_time(x, idx):
                return offsets[idx] + (x - edges[idx]) / rates[idx]

            t0, t1 = sample_time(start, starts), sample_time(end, ends)
            values, phasors, native_rms = window_metrics(line, start, end, t1 - t0, rates.min())
            windows.append(np.column_stack(((t0 + t1) / 2, values)))
            qa["cross_block_windows"] += int(np.count_nonzero(starts != ends))
            coherent_rms = values[:, [METRIC[f"rms_{line_name}_v"] for line_name in LINES]]
            qa["max_rms_delta_v"] = max(qa["max_rms_delta_v"], float(np.max(abs(native_rms - coherent_rms))))
            qa["max_fundamental_closure_v"] = max(
                qa["max_fundamental_closure_v"], float(np.max(abs(phasors.sum(axis=1))))
            )

            # One native-grid fit per chunk checks the interpolation and
            # line-voltage sequence calculation against a separate estimator.
            sample = np.arange(np.ceil(start[0]), np.ceil(end[0]), dtype=int)
            phi = 20 * np.pi * (sample - start[0]) / (end[0] - start[0])
            design = np.column_stack((np.cos(phi), np.sin(phi), np.ones(len(sample))))
            coeff = np.linalg.lstsq(design, phase[sample], rcond=None)[0]
            phase_fit = (coeff[0] - 1j * coeff[1]) / np.sqrt(2)
            line_fit = phase_fit - phase_fit[[1, 2, 0]]
            native_p, native_q = line_fit @ SEQUENCES
            phase_p, phase_q = phase_fit @ SEQUENCES
            native_vuf = abs(native_q) / abs(native_p)
            qa["native_fit_windows"] += 1
            qa["max_native_fit_vuf_delta"] = max(
                qa["max_native_fit_vuf_delta"], float(abs(native_vuf - values[0, METRIC["vuf"]]))
            )
            qa["max_native_fit_lvur_delta"] = max(
                qa["max_native_fit_lvur_delta"], float(abs(lvur(abs(line_fit)) - values[0, METRIC["lvur_fund"]]))
            )
            qa["max_phase_vs_line_vuf_delta"] = max(
                qa["max_phase_vs_line_vuf_delta"], float(abs(native_vuf - abs(phase_q) / abs(phase_p)))
            )
        global_start += sum(len(block.phase) for block in core)
        preceding = core[-1]
        core = [following, *islice(blocks, CHUNK_SECONDS - 1)] if following is not None else []

    if qa["blocks"] != 3600 or origin % 3600 != 0:
        raise ValueError(f"{path.name}: expected a complete UTC hour, found {qa['blocks']} records")
    w = np.concatenate(windows)
    qa.update(
        start_utc=utc(origin),
        end_utc_exclusive=utc(origin + qa["blocks"]),
        file_bytes=path.stat().st_size,
        windows=len(w),
        window_duration_sum_s=float(w[:, 1].sum()),
        first_window_start_offset_s=float(w[0, 0] - w[0, 1] / 2),
        last_window_end_offset_s=float(w[-1, 0] + w[-1, 1] / 2),
        max_interwindow_timing_gap_s=float(np.max(abs(np.diff(w[:, 0]) - (w[1:, 1] + w[:-1, 1]) / 2))),
    )
    return dict(file=path.name, origin_epoch_s=origin, qa=qa, windows=w)


def save_windows(recordings, elapsed_s):
    destination = HERE / "results" / "windows.json"
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    method = {
        "grid_samples": GRID_SIZE, "window_cycles": 10, "chunk_seconds": CHUNK_SECONDS,
        "file_edge_guard_s": FILE_EDGE_GUARD_S, "timing_bandpass_hz": [35, 65],
        "nominal_samplerate_hz": 25_000, "source_voltage_channels": CHANNELS[:3],
        "line_order": LINES, "adc_counts": 65536, "adc_range_v": 20,
        "environment": {"python": platform.python_version(), "numpy": np.__version__, "scipy": scipy.__version__},
        "elapsed_before_json_s": elapsed_s,
        "peak_rss_bytes_before_json": rss if sys.platform == "darwin" else 1024 * rss,
    }
    with destination.open("w") as stream:
        stream.write('{"method": ' + json.dumps(method) + ', "columns": ' + json.dumps(COLUMNS) + ', "recordings": [\n')
        for i, rec in enumerate(recordings):
            if i:
                stream.write(",\n")
            stream.write(json.dumps({k: v for k, v in rec.items() if k != "windows"}, allow_nan=False)[:-1])
            stream.write(', "windows": [\n')
            for j, row in enumerate(rec["windows"]):
                if j:
                    stream.write(",\n")
                stream.write(json.dumps(row.tolist(), allow_nan=False))
            stream.write("\n]}")
        stream.write("\n]}\n")


def main():
    start = time.monotonic()
    paths = sorted((ROOT / "data").glob("KIT-EDR-RAWLOG_EDR0002_T*.xml"))
    if len(paths) != 2:
        raise ValueError(f"Expected both KIT recordings, found {len(paths)}")
    (HERE / "results").mkdir(exist_ok=True)
    recordings = []
    for path in paths:
        rec = analyze_file(path)
        recordings.append(rec)
        print(f"{path.name}: {rec['qa']['blocks']} records, {rec['qa']['windows']} windows", flush=True)
    save_windows(recordings, time.monotonic() - start)
    print(f"Elapsed: {time.monotonic() - start:.1f} seconds", flush=True)


if __name__ == "__main__":
    main()
