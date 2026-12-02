"""Build field statistics and plot inputs from saved window metrics."""

import argparse
import csv
import json
import math
import sys
from pathlib import Path

import numpy as np

from analyze import HERE, ROOT, LINES, lvur, utc

sys.path.insert(0, str(ROOT / "paper"))
from compliance import D, U, u_minus, u_plus
from harmonics import fund_range, rms_thresholds

RESULTS = HERE / "results"
LABELS = ("on", "off", "unclassified")
TOLERANCE = 1e-12
PV_STEP_S = 15
AGGREGATION_S = 600
PERCENTILE = 0.95
LIMITS = (("1%", 0.01), ("1.3%", 0.013), ("2%", 0.02))


def describe(x):
    if len(x) == 0:
        return None
    return dict(zip(
        ("min", "p05", "median", "p95", "max", "mean"),
        map(float, [*np.quantile(x, [0, 0.05, 0.5, 0.95, 1]), np.mean(x)]),
    ))


def read_pv(path=None):
    path = Path(path) if path is not None else ROOT / "data" / "PVPower.csv"
    with path.open(encoding="utf-8-sig", newline="") as stream:
        rows = list(csv.DictReader(stream))
    utc_s = np.array([int(row["Time"]) / 1000 for row in rows])
    power = np.asarray([
        [float(row[f"WR{i:02}"]) if row[f"WR{i:02}"] != "undefined" else np.nan for i in range(1, 5)]
        for row in rows
    ])
    if np.any(np.diff(utc_s) <= 0):
        raise ValueError("PV timestamps are not strictly increasing")
    state = np.full(len(rows), LABELS.index("unclassified"))
    state[np.all(power > 0, axis=1)] = LABELS.index("on")
    state[np.all(power == 0, axis=1)] = LABELS.index("off")
    interval = np.full(len(rows), LABELS.index("unclassified"))
    stable = np.flatnonzero((state[:-1] == state[1:]) & (np.diff(utc_s) == PV_STEP_S))
    interval[stable] = state[stable]
    return utc_s, interval


def pv_state(time, pv):
    stamps, interval = pv
    indices = np.searchsorted(stamps, time, side="right") - 1
    return np.where(indices < 0, LABELS.index("unclassified"), interval[indices])


def window_data(rec, columns, pv):
    w = dict(zip(columns, np.asarray(rec["windows"]).T))
    w["time"] = rec["origin_epoch_s"] + w["offset_s"]
    duration = w["duration_s"]
    start, end = (pv_state(w["time"] + sign * duration / 2, pv) for sign in (-1, 1))
    w["pv"] = np.where(start == end, start, LABELS.index("unclassified"))
    for kind in ("nonfund", "thdf"):
        w[f"{kind}_max"] = np.maximum.reduce([w[f"{kind}_{line}"] for line in LINES])
    return w


def bracket_check(value, lo, hi, time):
    margin = np.minimum(value - lo, hi - value)
    failing = np.flatnonzero(margin < -TOLERANCE)
    return {
        "checked": len(value),
        "violations": len(failing),
        "minimum_margin": float(margin.min()),
        "examples_of_violations": [
            {"utc": utc(time[i]), "measured": float(value[i]), "lo": float(lo[i]), "hi": float(hi[i])}
            for i in failing[:5]
        ],
    }


def angle_and_envelopes(vuf, lf, angle):
    lower, upper = u_minus(lf), u_plus(lf)
    forward_lo, forward_hi = D(vuf), U(vuf)
    height = (vuf - lower) / (upper - lower)
    width = (lf - forward_lo) / (forward_hi - forward_lo)
    return {
        "vuf_over_lvur": describe(vuf / lf),
        "inverse_lower_ratio_u_minus_over_lvur": describe(lower / lf),
        "inverse_upper_ratio_u_plus_over_lvur": describe(upper / lf),
        "position_in_inverse_interval": describe(height),
        "position_in_forward_interval": describe(width),
        "within_inverse_span_of_endpoints": {
            str(t): {"lower": int(np.count_nonzero(height <= t)), "upper": int(np.count_nonzero(height >= 1 - t))}
            for t in (0.01, 0.05)
        },
        "folded_angle_deg": describe(angle),
        "folded_angle_histogram": {
            "edges_deg": list(range(0, 61, 10)),
            "counts": np.histogram(angle, list(range(0, 61, 10)))[0].tolist(),
        },
        "lvur_gt_vuf": int(np.count_nonzero(lf > vuf)),
    }


def decisions(reading, limit, compliant_threshold, violating_threshold, actual, keep):
    compliant = reading[keep] <= np.broadcast_to(compliant_threshold, reading.shape)[keep]
    violating = reading[keep] > np.broadcast_to(violating_threshold, reading.shape)[keep]
    truth = actual[keep] <= limit
    naive = reading[keep] <= limit
    uncertain = ~(compliant | violating)
    false_pass = int(np.count_nonzero(naive & ~truth))
    false_fail = int(np.count_nonzero(~naive & truth))
    n = len(truth)
    return {
        "windows": n,
        "guaranteed_compliant": int(np.count_nonzero(compliant)),
        "proved_violating": int(np.count_nonzero(violating)),
        "undecidable": int(np.count_nonzero(uncertain)),
        "undecidable_fraction": float(np.mean(uncertain)) if n else None,
        "undecidable_actually_violating": int(np.count_nonzero(uncertain & ~truth)),
        "actual_violating": int(np.count_nonzero(~truth)),
        "naive_errors": false_pass + false_fail,
        "naive_false_pass": false_pass,
        "naive_false_fail": false_fail,
        "incorrect_certificates": int(np.count_nonzero((compliant & ~truth) | (violating & truth))),
    }


def mean_decoupled_rms_thresholds(limit, tau):
    """Mean-decoupled RMS thresholds from Section 4.2: L_hi^dec <= D(limit), L_lo^dec > U(limit)."""
    c = np.sqrt(1.0 + np.asarray(tau, dtype=float) ** 2)
    comply = (1.0 + D(limit)) / c - 1.0
    violate = c * (1.0 + U(limit)) - 1.0
    return comply, violate


def compliance(w, limits):
    results = {}
    for name, limit in limits:
        fund_thresholds = D(limit), U(limit)
        rms_limits = np.array([rms_thresholds(limit, tau) for tau in w["nonfund_max"]]).T
        dec_limits = mean_decoupled_rms_thresholds(limit, w["nonfund_max"])
        results[name] = {
            "limit": limit,
            "fund_thresholds": dict(zip(("compliant_max", "violating_above"), map(float, fund_thresholds))),
            "rms_thresholds": {key: describe(x) for key, x in zip(("compliant_max", "violating_above"), rms_limits)},
            "rms_mean_decoupled_thresholds": {
                key: describe(x) for key, x in zip(("compliant_max", "violating_above"), dec_limits)
            },
        }
        for state, keep in (("all", np.ones(len(w["vuf"]), dtype=bool)), *(
            (label, w["pv"] == i) for i, label in enumerate(LABELS)
        )):
            results[name][state] = {
                "fund": decisions(w["lvur_fund"], limit, *fund_thresholds, w["vuf"], keep),
                "rms": decisions(w["lvur_rms"], limit, *rms_limits, w["vuf"], keep),
                "rms_mean_decoupled": decisions(w["lvur_rms"], limit, *dec_limits, w["vuf"], keep),
            }
    return results


def quadratic(x, axis=0):
    return np.sqrt(np.mean(x**2, axis=axis))


def aggregate(w, origin, pv, step, ten_minute):
    seconds = w["offset_s"]
    indices = np.floor(seconds / step).astype(int)
    epoch_starts = origin + np.arange(3600 // step) * step
    out = []
    for b, t in enumerate(epoch_starts):
        keep = indices == b
        row = {"start_utc": utc(t), "end_utc_exclusive": utc(t + step), "offset_s": b * step, "windows": int(keep.sum())}
        if not ten_minute:
            row["pv"] = LABELS[pv_state(t + step / 2, pv)]
        if np.any(keep):
            row.update({key: float(quadratic(w[key][keep])) for key in (
                "vuf", "thdf_max", "nonfund_max", "lvur_fund", "lvur_rms",
            )})
            if ten_minute:
                lf_bin = w["lvur_fund"][keep]
                vuf_lo, vuf_hi = u_minus(lf_bin), u_plus(lf_bin)
                vuf_hi_pool = float(quadratic(vuf_hi))
                l_max = float(np.max(lf_bin))
                secant_hi = float((u_plus(l_max) / l_max) * row["lvur_fund"]) if l_max > 0 else 0.0
                row.update(
                    window_duration_sum_s=float(w["duration_s"][keep].sum()),
                    lvur_fund_max=l_max,
                    vuf_bound_from_window_endpoints=[float(quadratic(vuf_lo)), vuf_hi_pool],
                    vuf_secant_upper_bound=secant_hi,
                    secant_excess_over_window_pooling=float(secant_hi - vuf_hi_pool),
                    direct_envelope_from_aggregated_lvur=[
                        float(u_minus(row["lvur_fund"])), float(u_plus(row["lvur_fund"])),
                    ],
                    vuf_ratio_of_aggregated_sequences=float(
                        quadratic(w["negative_sequence_v"][keep]) / quadratic(w["positive_sequence_v"][keep])
                    ),
                )
                r, f = [], []
                for line in LINES:
                    r.append(float(quadratic(w[f"rms_{line}_v"][keep])))
                    f.append(float(quadratic(np.hypot(w[f"fund_real_{line}_v"][keep], w[f"fund_imag_{line}_v"][keep]))))
                row.update(
                    aggregate_line_fund_v=f,
                    aggregate_line_rms_v=r,
                    thdf_by_line=[float(quadratic(w[f"thdf_{line}"][keep])) for line in LINES],
                    lvur_of_aggregated_fund_magnitudes=float(lvur(np.array(f))),
                    lvur_of_aggregated_rms_magnitudes=float(lvur(np.array(r))),
                )
        out.append(row)
    return out


def dataset_summary(w, limits):
    lf, lr, vuf = (w[key] for key in ("lvur_fund", "lvur_rms", "vuf"))
    sides = np.array([np.hypot(w[f"fund_real_{line}_v"], w[f"fund_imag_{line}_v"]) for line in LINES])
    semiperimeter = sides.sum(axis=0) / 2
    area = np.sqrt(semiperimeter * np.prod(semiperimeter - sides, axis=0))
    h = 4 * np.sqrt(3) * area / (sides**2).sum(axis=0)
    magnitude_only_vuf = np.sqrt((1 - h) / (1 + h))
    if np.max(abs(magnitude_only_vuf - vuf)) > TOLERANCE:
        raise ValueError("Phasor and magnitude-only VUF disagree")
    nonfund_lo, nonfund_hi = np.array([fund_range(x, y) for x, y in zip(lr, w["nonfund_max"])]).T
    harmonic_lo, harmonic_hi = np.array([fund_range(x, y) for x, y in zip(lr, w["thdf_max"])]).T
    groups = {}
    for i, label in enumerate(LABELS):
        keep = w["pv"] == i
        groups[label] = {
            "windows": int(keep.sum()),
            **{key: describe(w[key][keep]) for key in ("vuf", "thdf_max", "nonfund_max")},
        }
    return {
        "windows": len(vuf),
        "descriptive": {
            key: describe(w[key])
            for key in (
                "frequency_hz", "vuf", "lvur_fund", "lvur_rms", "thdf_max", "nonfund_max",
                *(f"thdf_{line}" for line in LINES),
            )
        },
        "envelopes": angle_and_envelopes(vuf, lf, w["folded_angle_deg"]),
        "checks": {
            "fund_envelope": bracket_check(vuf, u_minus(lf), u_plus(lf), w["time"]),
            "rms_corollary": bracket_check(lf, nonfund_lo, nonfund_hi, w["time"]),
            "harmonic_only_bracket_sensitivity": bracket_check(lf, harmonic_lo, harmonic_hi, w["time"]),
            "vuf_using_rms_corollary": bracket_check(vuf, u_minus(nonfund_lo), u_plus(nonfund_hi), w["time"]),
            "sequence_vs_heron_vuf_abs_delta": describe(abs(vuf - magnitude_only_vuf)),
            "rms_lvur_vs_native_abs_delta": describe(abs(lr - w["lvur_native_rms"])),
        },
        "pv": groups,
        "compliance": compliance(w, limits),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--windows", type=Path, default=RESULTS / "windows.json")
    ap.add_argument("--pv", type=Path, default=ROOT / "data" / "PVPower.csv")
    ap.add_argument("--out", type=Path, default=RESULTS / "summary.json")
    args = ap.parse_args()

    windows = json.loads(args.windows.read_bytes())
    pv = read_pv(args.pv)
    recs = [(rec, window_data(rec, windows["columns"], pv)) for rec in windows["recordings"]]
    pooled = {key: np.concatenate([w[key] for _, w in recs]) for key in recs[0][1]}
    ordered_u = np.sort(pooled["vuf"])
    rank = math.ceil(PERCENTILE * len(ordered_u))
    limits = (*LIMITS, ("observed_p95", float(ordered_u[rank - 1])))
    summary = {
        "provenance": {"dataset_doi": "10.5281/zenodo.16306034", "license": "CC BY 4.0"},
        "method": {
            **windows["method"], "pv_step_s": PV_STEP_S, "aggregation_s": AGGREGATION_S,
            "bracket_absolute_tolerance": TOLERANCE, "descriptive_limit_percentile": PERCENTILE,
            "descriptive_limit_nearest_rank": rank,
        },
        "pooled": dataset_summary(pooled, limits),
        "recordings": [],
    }
    for rec, w in recs:
        origin = rec["origin_epoch_s"]
        summary["recordings"].append({
            "file": rec["file"],
            "qa": rec["qa"],
            **dataset_summary(w, limits),
            "utc_10_min": aggregate(w, origin, pv, AGGREGATION_S, True),
            "utc_15_s": aggregate(w, origin, pv, PV_STEP_S, False),
        })
    rows = [b for rec in summary["recordings"] for b in rec["utc_10_min"]]
    for which in ("vuf_bound_from_window_endpoints", "direct_envelope_from_aggregated_lvur"):
        summary[which] = {
            "bins": len(rows),
            "outside": sum(not b[which][0] - TOLERANCE <= b["vuf"] <= b[which][1] + TOLERANCE for b in rows),
        }
    summary["secant_pooling_max_excess"] = float(max(b["secant_excess_over_window_pooling"] for b in rows))
    # Attainable endpoint configurations illustrate why a window theorem
    # cannot automatically be applied to a pair of separately pooled indices.
    example = np.array([0.0012, 0.0044])
    pooled_lvur = quadratic(example)
    summary["analytical_aggregation_example"] = {
        "window_lvur": example.tolist(),
        "aggregated_lvur": float(pooled_lvur),
        "quadratic_aggregation_of_lower_endpoints": float(quadratic(u_minus(example))),
        "lower_endpoint_at_aggregated_lvur": float(u_minus(pooled_lvur)),
        "quadratic_aggregation_of_upper_endpoints": float(quadratic(u_plus(example))),
        "upper_endpoint_at_aggregated_lvur": float(u_plus(pooled_lvur)),
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(summary, indent=2, allow_nan=False) + "\n")
    pooled_summary = summary["pooled"]
    print(pooled_summary["windows"], "windows")
    for name in ("fund_envelope", "rms_corollary", "vuf_using_rms_corollary"):
        print(name, pooled_summary["checks"][name]["violations"], "violations")
        if pooled_summary["checks"][name]["violations"]:
            raise ValueError("Envelope failure; see examples in summary.json")
    if any(dec["incorrect_certificates"] for rule in pooled_summary["compliance"].values() for dec in rule["all"].values()):
        raise ValueError("Incorrect compliance certificate; see summary.json")


if __name__ == "__main__":
    main()
