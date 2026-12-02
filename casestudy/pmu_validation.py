"""Boundary-crossing field validation on public synchronized three-phase PMU datasets.

Evaluates Theorem 1 and Corollary 1 (Table 1 thresholds) on two open-access,
independent real-world synchronized phasor datasets crossing 1%--4%+ VUF:
  1. LBNL Distribution PMU Event Library (480 V / 277 V LV distribution network,
     120 Hz, 65 raw event CSVs; https://github.com/LBNL-ETA/pmu_event_library).
  2. GridGnosis Project PMU Voltage Events (50 Hz Cyprus 132 kV substations,
     50 Hz, 6 substations x 3 voltage events, CC BY 4.0; DOI: 10.5281/zenodo.20308780).

Usage:
  python3 casestudy/pmu_validation.py --lbnl <path_to_pmu_event_library> \
      --gridgnosis <path_to_unpacked_gridgnosis_voltage_events>
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import re
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "paper"))
from compliance import D, U, u_minus, u_plus

A = np.exp(2j * np.pi / 3)
TOLERANCE = 1e-12
TABLE1_LIMITS = (
    ("1.0%", 0.01),
    ("1.3%", 0.013),
    ("1.5%", 0.015),
    ("2.0%", 0.02),
    ("2.6%", 0.026),
    ("4.0%", 0.04),
)


def compute_vuf_lvur(va: np.ndarray, vb: np.ndarray, vc: np.ndarray):
    vab = va - vb
    vbc = vb - vc
    vca = vc - va
    p = (vab + A * vbc + (A**2) * vca) / 3.0
    q = (vab + (A**2) * vbc + A * vca) / 3.0
    vuf = np.abs(q) / np.abs(p)
    m = np.column_stack((np.abs(vab), np.abs(vbc), np.abs(vca)))
    mean = m.mean(axis=1, keepdims=True)
    lvur = np.max(np.abs(m / mean - 1.0), axis=1)
    return vuf, lvur


def load_lbnl(root: Path):
    files = sorted(root.rglob("*_raw_data.csv"))
    need = [
        "L1-Mag [Vrms]", "L1-Ang [Deg]",
        "L2-Mag [Vrms]", "L2-Ang [Deg]",
        "L3-Mag [Vrms]", "L3-Ang [Deg]",
    ]
    vufs, lvurs = [], []
    file_count = 0
    dropped = 0
    for f in files:
        with f.open(newline="", encoding="utf-8-sig") as fh:
            reader = csv.DictReader(fh)
            cols = reader.fieldnames or []
            if not all(c in cols for c in need):
                continue
            rows = []
            for r in reader:
                try:
                    vals = [float(r[c]) for c in need]
                    if all(math.isfinite(x) for x in vals) and vals[0] > 0 and vals[2] > 0 and vals[4] > 0:
                        rows.append(vals)
                    else:
                        dropped += 1
                except Exception:
                    dropped += 1
            if not rows:
                continue
            arr = np.asarray(rows)
            va = arr[:, 0] * np.exp(1j * np.deg2rad(arr[:, 1]))
            vb = arr[:, 2] * np.exp(1j * np.deg2rad(arr[:, 3]))
            vc = arr[:, 4] * np.exp(1j * np.deg2rad(arr[:, 5]))
            vuf, lvur = compute_vuf_lvur(va, vb, vc)
            if np.median(vuf) > 1.0:
                vuf, lvur = compute_vuf_lvur(va, vc, vb)
            vufs.append(vuf)
            lvurs.append(lvur)
            file_count += 1
    return file_count, dropped, np.concatenate(vufs), np.concatenate(lvurs)


def load_gridgnosis(root: Path):
    """Load the primary energized voltage bus (first live Mag_VA_<bus>_<bay> triplet) per CSV."""
    files = sorted(
        p for p in root.rglob("*.csv")
        if "__MACOSX" not in p.parts and not p.name.startswith("._")
    )
    vufs, lvurs = [], []
    file_count = 0
    dropped = 0
    selected_bays = {}
    for f in files:
        with f.open(newline="", encoding="utf-8-sig") as fh:
            reader = csv.DictReader(fh)
            cols = [c.strip() for c in (reader.fieldnames or [])]
            va_mags = [c for c in cols if re.fullmatch(r"Mag_VA_\d+_\d+", c)]
            if not va_mags:
                continue
            raw_rows = [{k.strip(): v for k, v in r.items()} for r in reader]
            best_rows = []
            best_suf = None
            best_drop = 0
            for va_col in va_mags:
                suffix = va_col.removeprefix("Mag_VA_")
                need = [
                    f"Mag_VA_{suffix}", f"Angle_VA_{suffix}",
                    f"Mag_VB_{suffix}", f"Angle_VB_{suffix}",
                    f"Mag_VC_{suffix}", f"Angle_VC_{suffix}",
                ]
                if not all(c in cols for c in need):
                    continue
                rows = []
                d_cnt = 0
                for r in raw_rows:
                    try:
                        vals = [float(r[c]) for c in need]
                        if all(math.isfinite(x) for x in vals) and vals[0] > 0 and vals[2] > 0 and vals[4] > 0:
                            rows.append(vals)
                        else:
                            d_cnt += 1
                    except Exception:
                        d_cnt += 1
                if len(rows) > len(best_rows):
                    best_rows = rows
                    best_suf = suffix
                    best_drop = d_cnt
                    if d_cnt == 0:
                        break
            if not best_rows:
                continue
            dropped += best_drop
            selected_bays[f"{f.parent.name}/{f.name}"] = best_suf
            arr = np.asarray(best_rows)
            scale = np.pi / 180.0 if np.max(np.abs(arr[:, [1, 3, 5]])) > 7.0 else 1.0
            va = arr[:, 0] * np.exp(1j * arr[:, 1] * scale)
            vb = arr[:, 2] * np.exp(1j * arr[:, 3] * scale)
            vc = arr[:, 4] * np.exp(1j * arr[:, 5] * scale)
            vuf, lvur = compute_vuf_lvur(va, vb, vc)
            if np.median(vuf) > 1.0:
                vuf, lvur = compute_vuf_lvur(va, vc, vb)
            vufs.append(vuf)
            lvurs.append(lvur)
            file_count += 1
    return file_count, dropped, selected_bays, np.concatenate(vufs), np.concatenate(lvurs)


def summarize_dataset(name: str, files: int, dropped: int, vuf: np.ndarray, lvur: np.ndarray, extra: dict | None = None):
    dom = vuf < 1.0
    v = vuf[dom]
    l = lvur[dom]
    lo = u_minus(l)
    hi = np.where(l < 0.5, u_plus(l), 1.0)
    env_viol = int(np.count_nonzero((v < lo - TOLERANCE) | (v > hi + TOLERANCE)))
    margin = float(np.minimum(v - lo, hi - v).min())
    if env_viol:
        raise ValueError(f"{name}: {env_viol} envelope violations!")

    thresholds = {}
    for label, V in TABLE1_LIMITS:
        Dv, Uv = float(D(V)), float(U(V))
        comp = l <= Dv
        viol = l > Uv
        undec = ~(comp | viol)
        truth_gt = v > V
        false_cert = int(np.count_nonzero((comp & truth_gt) | (viol & ~truth_gt)))
        if false_cert:
            raise ValueError(f"{name} at {label}: {false_cert} false certificates!")
        fp_mask = (l <= V) & truth_gt
        worst_fp = None
        if np.any(fp_mask):
            fp_idx = np.flatnonzero(fp_mask)
            best_i = int(fp_idx[np.argmax(v[fp_idx])])
            worst_fp = {"lvur": float(l[best_i]), "vuf": float(v[best_i])}
        thresholds[label] = {
            "limit": V,
            "exceedances": int(truth_gt.sum()),
            "certified_below_or_equal": int(comp.sum()),
            "certified_above": int(viol.sum()),
            "undecidable": int(undec.sum()),
            "undecidable_fraction": float(undec.mean()),
            "false_certificates": false_cert,
            "naive_false_pass": int(fp_mask.sum()),
            "naive_false_fail": int(np.count_nonzero((l > V) & ~truth_gt)),
            "worst_naive_false_pass": worst_fp,
        }

    out = {
        "name": name,
        "files": files,
        "dropped_invalid_rows": dropped,
        "frames_total": int(len(vuf)),
        "frames_positive_sequence_dominant": int(dom.sum()),
        "vuf_min": float(v.min()),
        "vuf_median": float(np.median(v)),
        "vuf_p95": float(np.quantile(v, 0.95)),
        "vuf_max": float(v.max()),
        "lvur_max": float(l.max()),
        "max_abs_vuf_minus_lvur": float(np.max(np.abs(v - l))),
        "lvur_gt_vuf_count": int(np.count_nonzero(l > v)),
        "lvur_gt_vuf_fraction": float(np.mean(l > v)),
        "envelope_violations": env_viol,
        "envelope_min_margin": margin,
        "thresholds": thresholds,
    }
    if extra:
        out.update(extra)
    return out, l, v


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lbnl", type=Path, required=True)
    ap.add_argument("--gridgnosis", type=Path, required=True)
    ap.add_argument("--out", type=Path, default=HERE / "results" / "pmu_summary.json")
    ap.add_argument("--points-out", type=Path, default=None, help="Optional NPZ for Fig. 3b plotting")
    args = ap.parse_args()

    lf_cnt, l_drop, l_vuf, l_lvur = load_lbnl(args.lbnl)
    gf_cnt, g_drop, g_bays, g_vuf, g_lvur = load_gridgnosis(args.gridgnosis)

    l_sum, l_l, l_v = summarize_dataset(
        "LBNL 480 V LV Distribution uPMU Event Library",
        lf_cnt, l_drop, l_vuf, l_lvur,
        extra={"source": "https://github.com/LBNL-ETA/pmu_event_library", "sampling_hz": 120, "nominal_hz": 60},
    )
    g_sum, g_l, g_v = summarize_dataset(
        "GridGnosis 50 Hz Multi-Substation PMU Voltage Events",
        gf_cnt, g_drop, g_vuf, g_lvur,
        extra={"doi": "10.5281/zenodo.20308780", "license": "CC BY 4.0", "sampling_hz": 50, "nominal_hz": 50, "selected_bays": g_bays},
    )

    pooled_v = np.concatenate([l_v, g_v])
    pooled_l = np.concatenate([l_l, g_l])
    p_sum, _, _ = summarize_dataset("Pooled PMU Boundary Validation", lf_cnt + gf_cnt, l_drop + g_drop, pooled_v, pooled_l)

    report = {"lbnl": l_sum, "gridgnosis": g_sum, "pooled": p_sum}
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + "\n")

    if args.points_out is not None:
        np.savez_compressed(args.points_out, lbnl_lvur=l_l, lbnl_vuf=l_v, gg_lvur=g_l, gg_vuf=g_v)

    for key in ("lbnl", "gridgnosis", "pooled"):
        s = report[key]
        t2 = s["thresholds"]["2.0%"]
        print(
            f"{key:11s}: files={s['files']:2d} frames={s['frames_positive_sequence_dominant']:5d} "
            f"VUF=[{s['vuf_min']*100:.3f}%, {s['vuf_max']*100:.3f}%] env_viol={s['envelope_violations']} "
            f"@2%: exc={t2['exceedances']} undec={t2['undecidable']} ({t2['undecidable_fraction']*100:.2f}%) "
            f"false_cert={t2['false_certificates']} naive_fp={t2['naive_false_pass']} naive_ff={t2['naive_false_fail']}"
        )


if __name__ == "__main__":
    main()
