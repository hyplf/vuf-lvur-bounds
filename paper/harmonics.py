"""Sharp generalized Corollary 2: RMS-meter & gain-mismatch LVUR vs fundamental LVUR.

Under r_k = m_k * eta_k with a <= eta_k <= b (c = b / a >= 1), covering:
  - broadband line-voltage non-fundamental ratio <= tau: a = 1, b = sqrt(1 + tau^2), c = sqrt(1 + tau^2)
  - per-channel PT/voltmeter gain mismatch +-eps:       a = 1 - eps, b = 1 + eps, c = (1 + eps) / (1 - eps)
  - both combined:                                       c = sqrt(1 + tau^2) * (1 + eps) / (1 - eps)
"""
import json
from pathlib import Path
import numpy as np
from compliance import U, D, down_percent, up_percent


def factor_c(tau=0.0, eps=0.0):
    return np.sqrt(1.0 + tau * tau) * (1.0 + eps) / (1.0 - eps)


def fund_range_c(Lr, c):
    Lr = np.asarray(Lr, dtype=float)
    c = np.asarray(c, dtype=float)
    hi = (2.0 * (c - 1.0) + (2.0 * c + 1.0) * Lr) / (c + 2.0 + (c - 1.0) * Lr)
    lo = np.maximum(0.0, ((c + 2.0) * Lr - 2.0 * (c - 1.0)) / ((2.0 * c + 1.0) - (c - 1.0) * Lr))
    if np.ndim(Lr) == 0 and np.ndim(c) == 0:
        return float(lo), float(hi)
    return lo, hi


def fund_range(Lr, tau, eps=0.0):
    return fund_range_c(Lr, factor_c(tau, eps))


def rms_thresholds(V, tau, eps=0.0):
    c = factor_c(tau, eps)
    d = D(V)
    u = U(V)
    # L_hi(R, c) <= D(V)  <=>  R <= L_lo(D(V), c)
    # L_lo(R, c) >  U(V)  <=>  R >  L_hi(U(V), c)
    comply, _ = fund_range_c(d, c)
    _, violate = fund_range_c(u, c)
    return float(comply), float(violate)


if __name__ == "__main__":
    out = []
    for tau in [0.0, 0.03, 0.05, 0.08]:
        for V in [0.02, 0.04]:
            a, b = rms_thresholds(V, tau)
            out.append(dict(THD=tau, eps=0.0, V=V, comply=a, violate=b))
            print(
                f"THD<={tau*100:g}%  V={V*100:g}%: "
                f"RMS-LVUR <= {down_percent(a):.4f}% certifies VUF<=V ; "
                f"> {up_percent(b):.4f}% certifies VUF>V"
            )
    # Illustrative channel gain mismatch (eps = 0.1%, 0.2%) at V = 2%
    for eps in [0.001, 0.002]:
        a, b = rms_thresholds(0.02, 0.0, eps=eps)
        out.append(dict(THD=0.0, eps=eps, V=0.02, comply=a, violate=b))
        print(
            f"Gain+-{eps*100:.1f}%  V=2%: "
            f"LVUR <= {down_percent(a):.4f}% certifies VUF<=2% ; "
            f"> {up_percent(b):.4f}% certifies VUF>2%"
        )
    # Combined THD <= 5% and gain mismatch +-0.1% at V = 2%
    a, b = rms_thresholds(0.02, 0.05, eps=0.001)
    out.append(dict(THD=0.05, eps=0.001, V=0.02, comply=a, violate=b))
    print(
        f"THD<=5% + Gain+-0.1%  V=2%: "
        f"RMS-LVUR <= {down_percent(a):.4f}% certifies VUF<=2% ; "
        f"> {up_percent(b):.4f}% certifies VUF>2%"
    )
    (Path(__file__).resolve().parent / "harmonics.json").write_text(json.dumps(out, indent=1) + "\n")

    # Brute-force check over 200,000 random triples with combined distortion & gain mismatch
    rng = np.random.default_rng(1)
    N = 200_000
    tau = rng.uniform(0.0, 0.10, N)
    eps = rng.uniform(0.0, 0.005, N)
    a_lo = 1.0 - eps
    b_hi = (1.0 + eps) * np.sqrt(1.0 + tau * tau)
    c = b_hi / a_lo
    m = 1.0 + rng.uniform(-0.15, 0.15, (N, 3))
    s = a_lo[:, None] + rng.uniform(0.0, 1.0, (N, 3)) * (b_hi - a_lo)[:, None]
    r = m * s
    Lf = np.max(np.abs(m / m.mean(axis=1, keepdims=True) - 1.0), axis=1)
    Lr = np.max(np.abs(r / r.mean(axis=1, keepdims=True) - 1.0), axis=1)
    lo, hi = fund_range_c(Lr, c)
    worst = float(max(np.max(Lf - hi), np.max(lo - Lf)))
    print("max violation of sharp [lo,hi] over 2e5 random cases:", worst)
    assert worst <= 1e-13
