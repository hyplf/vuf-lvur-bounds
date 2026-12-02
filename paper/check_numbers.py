"""Gate 1: every number with >=2 decimals in paper/manuscript.tex must be reproduced here.
Thresholds and interval endpoints are checked in their outward-rounded form:
guarantee thresholds and lower endpoints rounded down, violation thresholds and upper endpoints rounded up."""
import json
import re
from pathlib import Path
import numpy as np
from compliance import U, D, u_minus, u_plus
import harmonics

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent if (HERE.parent / "casestudy").exists() else HERE.parents[1]

dn = lambda x: f"{np.floor(x * 1e6) / 1e4:.4f}"
up = lambda x: f"{np.ceil(x * 1e6) / 1e4:.4f}"

k = (7 - np.sqrt(33)) / 2
us = (2 * k - 1) / (1 - k * k)
gs = 2 * (1 + k) ** 2 * (1 - k) / (2 - k) ** 2

expect = {}


def add(val, why):
    expect.setdefault(val, []).append(why)


for L in [0.02, 0.05, 0.10, 0.20]:
    add(dn(u_minus(L)), f"u-({L}) down")
    add(up(u_plus(L)), f"u+({L}) up")

for V in [0.01, 0.013, 0.015, 0.02, 0.026, 0.03, 0.04]:
    add(dn(D(V)), f"D({V}) down")
    add(up(U(V)), f"U({V}) up")

# Exact 5dp references and outward-rounded elementary thresholds at 2%
add(f"{D(0.02) * 100:.5f}", "D(2%) 5dp")
add(f"{U(0.02) * 100:.5f}", "U(2%) 5dp")
elem_lo_2 = (np.sqrt(3) / 2) * 0.02 / (1 + 0.02**2)
elem_hi_2 = 0.02 * (1 + 0.02 / 4)
add(dn(elem_lo_2), "simple lower 2% outward down")
add(up(elem_hi_2), "simple upper 2% outward up")
elem_gap_2 = max(
    D(0.02) - np.floor(elem_lo_2 * 1e6) / 1e6,
    np.ceil(elem_hi_2 * 1e6) / 1e6 - U(0.02),
)
add(up(elem_gap_2), "outward elementary bound gap at 2%")

# Rounded readings
add(dn(u_minus(0.0195)), "rounded reading lo")
add(up(u_plus(0.0205)), "rounded reading hi")

# Sharp generalized Corollary 2 (harmonics + gain mismatch)
for tau in (0.03, 0.05):
    a, b = harmonics.rms_thresholds(0.02, tau)
    add(dn(a), f"sharp rms comply {tau}")
    add(up(b), f"sharp rms violate {tau}")
    add(f"{(b - a) * 100:.2f}", f"sharp rms band width {tau}")

a_g2, b_g2 = harmonics.rms_thresholds(0.02, 0.0, eps=0.002)
add(dn(a_g2), "gain +-0.2% comply")
add(up(b_g2), "gain +-0.2% violate")
add(f"{(b_g2 - a_g2) * 100:.2f}", "gain +-0.2% band width")

a_comb, b_comb = harmonics.rms_thresholds(0.02, 0.05, eps=0.001)
add(dn(a_comb), "5% THD + +-0.1% gain comply")
add(up(b_comb), "5% THD + +-0.1% gain violate")

# Physical closed-residual one-low check at V=2%, tau=5%
c5 = np.sqrt(1 + 0.05**2)
Uv2 = U(0.02)
r_phys = np.array([1 - Uv2, c5 * (1 + Uv2 / 2), c5 * (1 + Uv2 / 2)])
v_phys = float(np.max(np.abs(r_phys / r_phys.mean() - 1)))
add(f"{v_phys * 100:.4f}", "physically closed one-low violation at 2%, 5% THD")
_, b5 = harmonics.rms_thresholds(0.02, 0.05)
add(f"{(b5 - v_phys) * 100:.4f}", "closure gap at 2%, 5% THD")

# Universal multiplier & operating range constants
add(f"{gs:.6f}", "g*")
add(f"{us:.6f}", "u*")
add(f"{np.floor(D(0.05) / 0.05 * 1e8) / 1e8:.8f}", "D/u 5% outward 8dp")
add(f"{np.ceil(U(0.05) / 0.05 * 1e8) / 1e8:.8f}", "g 5% outward 8dp")
add(f"{np.floor(D(0.05) / 0.05 * 1e4) / 1e4:.4f}", "D/u 5% outward 4dp")
add(f"{np.ceil(U(0.05) / 0.05 * 1e4) / 1e4:.4f}", "g 5% outward 4dp")
add(f"{np.ceil((U(0.05) / 0.05 - 1) * 10000) / 100:.2f}", "max percent overstatement on u<=5% outward up")
add(f"{np.ceil((1 - D(0.05) / 0.05) * 10000) / 100:.2f}", "max percent understatement on u<=5% outward up")
add(f"{(U(0.02) - D(0.02)) * 100:.2f}", "undecidable band width at 2%")
add(f"{u_plus(0.02) / 0.02:.4f}", "u+/L 2%")
add(f"{u_plus(0.20) / 0.20:.4f}", "u+/L 20%")
add(f"{2 / np.sqrt(3):.4f}", "2/sqrt3")
add(f"{D(0.02) / 0.02:.4f}", "D/u 2%")
add(f"{D(0.03) / 0.03:.4f}", "D/u 3%")
add(f"{U(0.02) / 0.02:.4f}", "g 2%")
add(f"{U(0.03) / 0.03:.4f}", "g 3%")

# NEMA derating shift values: outward-rounded U(u) at 2%, 3%, 4% plus exact 5dp references at 4.9433% and u_-(5%)
for u_v in (0.02, 0.03, 0.04):
    add(up(U(u_v)), f"U({u_v*100:.0f}%) outward up")
add(f"{np.floor(U(0.049433) * 1e7) / 1e5:.5f}", "U(4.9433%) 5dp truncated")
add(f"{np.floor(u_minus(0.05) * 1e7) / 1e5:.5f}", "u-(5%) 5dp truncated")
add(f"{(U(0.05) - 0.05) * 100:.3f}", "max U(u)-u on u<=5%")

# Two-stage pooling secant slopes (outward-rounded UP!) & counterexample
add(f"{np.ceil((u_plus(0.025) / 0.025) * 1e4) / 1e4:.4f}", "secant slope 2.5% outward up")
add(f"{np.ceil((u_plus(0.05) / 0.05) * 1e4) / 1e4:.4f}", "secant slope 5% outward up")
L2_ce = 0.024488
add(f"{L2_ce * 100:.4f}", "pooling counterexample L2")
add(f"{(u_plus(L2_ce) / np.sqrt(2)) * 100:.4f}", "pooling counterexample u_agg")

# Pillay one-high construction lower ends (d=+L, w=0 family; outward-rounded DOWN)
for L in (0.10, 0.20):
    H = (1 + L) * np.sqrt(1 - 2 * L) / (1 + L * L / 2)
    add(dn(np.sqrt((1 - H) / (1 + H))), f"Pillay construction {L} outward down")

# Registered literature, standard, and layout values
for v, why in [
    ("19.50", "Chen 2013 GA Table 4 (d0=0)"),
    ("23.56", "Chen 2013 GA Table 4 (d0=0)"),
    ("19.36", "Chen 2013 GA Table 5 (d0!=0)"),
    ("23.79", "Chen 2013 GA Table 5 (d0!=0)"),
    ("0.866", "Zabihi table"),
    ("1.005", "Zabihi table"),
    ("1.007", "Zabihi table"),
    ("0.15", "Class A uncertainty / 0.15 Hz first-order"),
    ("1.79", "approx composed lo"),
    ("2.51", "approx composed hi"),
    ("0.05", "rounding half-width"),
    ("0.62", "figure width"),
    ("0.60", "figure width"),
    ("4.37", "Lean version"),
    ("4.2", "GB/T / EN clause"),
    ("7.2", "IEC 60034-1 clause"),
]:
    add(v, why)

c = json.load((ROOT / "results" / "composition.json").open())["u_given_measured_L_002_at_plus_02Hz"]
assert abs(c[0] - 0.0179) < 1e-3 and abs(c[1] - 0.0251) < 1e-3

# KIT field summary numbers
kit_all = json.load((ROOT / "casestudy" / "results" / "summary.json").open())
f = kit_all["pooled"]
d = f["descriptive"]
n = f["windows"]
assert n == 36004

add(f"{d['vuf']['min'] * 100:.3f}", "KIT VUF min")
add(f"{d['vuf']['max'] * 100:.3f}", "KIT VUF max")
add(f"{d['vuf']['p95'] * 100:.4f}", "KIT p95 limit")
add(f"{f['compliance']['observed_p95']['all']['fund']['undecidable_fraction'] * 100:.2f}", "KIT undecidable fund")
add(f"{f['compliance']['observed_p95']['all']['rms']['undecidable_fraction'] * 100:.2f}", "KIT undecidable sharp rms")
dec_p95 = f["compliance"]["observed_p95"]["all"]["rms_mean_decoupled"]
assert dec_p95["proved_violating"] == 5 and dec_p95["incorrect_certificates"] == 0
add(f"{dec_p95['undecidable_fraction'] * 100:.2f}", "KIT undecidable mean-decoupled rms")
sec_excess_pp = kit_all["secant_pooling_max_excess"] * 100.0
assert 0.0 <= sec_excess_pp < 1e-4, f"Unexpected KIT 10-min secant excess: {sec_excess_pp} pp"
add(f"{np.ceil(sec_excess_pp * 1e4) / 1e4:.4f}", "KIT 10-min secant excess 4dp upper bound")
max_10m_vuf = max(b["vuf"] for r in kit_all["recordings"] for b in r["utc_10_min"])
add(f"{max_10m_vuf * 100:.4f}", "KIT max 10-min VUF")

# PMU boundary-crossing validation numbers (LBNL + GridGnosis)
pmu = json.load((ROOT / "casestudy" / "results" / "pmu_summary.json").open())
for key in ("lbnl", "gridgnosis", "pooled"):
    s = pmu[key]
    add(f"{s['vuf_min'] * 100:.3f}", f"{key} VUF min")
    add(f"{s['vuf_max'] * 100:.3f}", f"{key} VUF max")
    add(f"{s['max_abs_vuf_minus_lvur'] * 100:.3f}", f"{key} max |VUF-LVUR|")
    add(f"{s['lvur_gt_vuf_fraction'] * 100:.2f}", f"{key} LVUR>VUF %")
    for lim, row in s["thresholds"].items():
        add(f"{row['undecidable_fraction'] * 100:.2f}", f"{key} {lim} undecidable %")
        wfp = row.get("worst_naive_false_pass")
        if wfp is not None:
            add(f"{wfp['lvur'] * 100:.4f}", f"{key} {lim} worst naive false pass LVUR")
            add(f"{wfp['vuf'] * 100:.4f}", f"{key} {lim} worst naive false pass VUF")

raw_tex = (HERE / "manuscript.tex").read_text()
tex = re.sub(r"(doi:[^\s,}]+|https?://[^\s,}]+|arXiv:[^\s,}]+|NAPS46351\.\d+\.\d+)", "", raw_tex)
found = set(re.findall(r"\d+\.\d{2,}", tex))
missing = sorted(num for num in found if num not in expect)
print("numbers in text:", len(found))
print("UNVERIFIED:", missing or "none")
assert not missing, f"Unverified numbers found: {missing}"
