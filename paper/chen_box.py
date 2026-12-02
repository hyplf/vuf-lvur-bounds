"""Extremes of VUF at fixed LVUR under the Chen et al. (2013) box [0.85, 1.15] x [-15, 15] deg.

Numerical multistart optimisation (not a formal certificate) illustrating how phase-to-neutral
box constraints interact with zero-sequence voltage:
  - zero_seq_zero: enforcing V_0 = 0 inside phase magnitudes [0.85, 1.15] restricts L = 20%
    to VUF <= 19.743% (below Chen et al. Table 4's 23.56%, which requires phase magnitudes
    outside +-15% when V_0 = 0; reaching 23.56% at L = 20% with V_0 = 0 requires >= +-20.6%).
  - zero_seq_free: freeing V_0 (which leaves all line-to-line voltages invariant) shifts the
    neutral into the box and recovers the full unconstrained interval [19.323%, 23.809%],
    confirming that Chen et al. Table 5's narrower [19.36%, 23.79%] reflects finite-budget GA
    optimisation rather than box truncation.
"""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

a = np.exp(2j * np.pi / 3)
rng = np.random.default_rng(7)


def phases(x):
    m = x[:3]
    d = np.radians(x[3:])
    base = np.array([0, -2 * np.pi / 3, 2 * np.pi / 3])
    return m * np.exp(1j * (base + d))


def line(x):
    V = phases(x)
    return np.array([V[0] - V[1], V[1] - V[2], V[2] - V[0]])


def lvur(x):
    m = abs(line(x))
    return np.max(abs(m - m.mean())) / m.mean()


def vuf(x):
    L = line(x)
    p = (L[0] + a * L[1] + a * a * L[2]) / 3
    n = (L[0] + a * a * L[1] + a * L[2]) / 3
    return abs(n) / abs(p)


def zero_seq(x):
    V = phases(x)
    s = V.sum() / 3
    return [s.real, s.imag]


bounds = [(0.85, 1.15)] * 3 + [(-15, 15)] * 3


def extreme(L, sign, enforce_zero_seq=True, starts=400):
    best = None
    for _ in range(starts):
        x0 = np.r_[rng.uniform(0.85, 1.15, 3), rng.uniform(-15, 15, 3)]
        cons = [{"type": "eq", "fun": lambda x: lvur(x) - L}]
        if enforce_zero_seq:
            cons.append({"type": "eq", "fun": zero_seq})
        r = minimize(
            lambda x: sign * vuf(x),
            x0,
            bounds=bounds,
            constraints=cons,
            method="SLSQP",
            options={"maxiter": 500, "ftol": 1e-12},
        )
        ok_z = (not enforce_zero_seq) or max(map(abs, zero_seq(r.x))) < 1e-8
        if r.success and abs(lvur(r.x) - L) < 1e-8 and ok_z:
            v = float(vuf(r.x))
            if best is None or sign * v < sign * best:
                best = v
    return best


if __name__ == "__main__":
    out = {}
    for L in (0.05, 0.10, 0.20):
        lo_z0, hi_z0 = extreme(L, 1, True), extreme(L, -1, True)
        lo_zf, hi_zf = extreme(L, 1, False), extreme(L, -1, False)
        out[f"{L:.2f}"] = {
            "zero_seq_zero": {"min": lo_z0, "max": hi_z0},
            "zero_seq_free": {"min": lo_zf, "max": hi_zf},
        }
        print(
            f"LVUR={L*100:.0f}%: "
            f"V0=0 box VUF in [{lo_z0*100:.3f}, {hi_z0*100:.3f}]% ; "
            f"V0 free box VUF in [{lo_zf*100:.3f}, {hi_zf*100:.3f}]%"
        )
    Path(__file__).with_suffix(".json").write_text(json.dumps(out, indent=1) + "\n")
