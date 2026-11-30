"""Figures 1 and 2 for the paper, styled to match Figure 3 (casestudy/plot.py)."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import numpy as np
from compliance import U, D, u_minus, u_plus

HERE = Path(__file__).resolve().parent
WIDTH_IN = 3.4
DPI = 450

with TemporaryDirectory(dir=HERE, prefix=".mpl-") as cache:
    os.environ["MPLCONFIGDIR"] = cache
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    rc = {
        "font.family": "serif",
        "font.serif": ["STIXGeneral", "DejaVu Serif"],
        "mathtext.fontset": "stix",
        "font.size": 8.5,
        "axes.titlesize": 8.5,
        "axes.linewidth": 0.55,
        "axes.spines.right": False,
        "axes.spines.top": False,
        "xtick.labelsize": 7.4,
        "ytick.labelsize": 7.4,
        "xtick.major.width": 0.55,
        "ytick.major.width": 0.55,
        "xtick.major.size": 2.6,
        "ytick.major.size": 2.6,
        "legend.frameon": False,
        "legend.fontsize": 6.8,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "savefig.facecolor": "white",
    }

    with plt.rc_context(rc):
        # Fig 1: inverse interval VUF/L range for a given LVUR reading L
        L = np.linspace(1e-4, 0.25, 500)
        fig, ax = plt.subplots(figsize=(WIDTH_IN, 2.45), layout="constrained")
        ax.fill_between(L * 100, u_minus(L) / L, u_plus(L) / L,
                        color="#ebedf2", linewidth=0, label="Exact interval (Theorem 1)")
        ax.plot(L * 100, u_minus(L) / L, color="#292d35", lw=0.95)
        ax.plot(L * 100, u_plus(L) / L, color="#292d35", lw=0.95)
        pil = {2: (2, 2.3), 5: (5, 5.8), 10: (10.3, 11.6), 20: (21, 23.8)}
        for i, (l_val, (lo, hi)) in enumerate(pil.items()):
            ax.plot([l_val, l_val], [lo / l_val, hi / l_val], color="#245581", lw=2.2, alpha=0.82,
                    solid_capstyle="butt", label="Pillay & Manyage (Table 1)" if i == 0 else None)
        ax.plot([20.45, 20.45], [19.50 / 20, 23.56 / 20], color="#246e5f", lw=2.2, alpha=0.88,
                solid_capstyle="butt", label="Chen et al. (GA, 20%)")
        ax.axhline(2 / np.sqrt(3), color="#934829", lw=0.9, ls=":",
                   label=r"Approx. bound $2/\sqrt{3}$ (Girigoudar et al.)")
        ax.axhline(1.0, color="#545862", lw=0.7, ls="-.", label=r"Equal-index line ($\mathrm{VUF}=L$)")
        ax.set_xlabel("LVUR reading $L$ (%)")
        ax.set_ylabel("Attainable VUF / $L$")
        ax.set_xlim(0, 25)
        ax.set_ylim(0.94, 1.40)
        ax.legend(loc="upper left", ncol=1, handlelength=1.5, labelspacing=0.28)
        fig.savefig(HERE / "fig_inverse.pdf")
        fig.savefig(HERE / "fig_inverse.png", dpi=DPI)
        plt.close(fig)

        # Fig 2: forward envelopes of LVUR/VUF vs VUF
        u = np.linspace(1e-4, 0.60, 650)
        fig, ax = plt.subplots(figsize=(WIDTH_IN, 2.45), layout="constrained")
        ax.fill_between(u * 100, D(u) / u, U(u) / u,
                        color="#ebedf2", linewidth=0, label="Attainable region (exact)")
        ax.plot(u * 100, U(u) / u, color="#292d35", lw=0.95, ls="-", label=r"Upper envelope $g(u)$")
        ax.plot(u * 100, D(u) / u, color="#292d35", lw=0.95, ls="--", label=r"Lower envelope $D(u)/u$")
        ax.axhline(1.0, color="#934829", lw=0.85, ls=":", label=r"First-order bounds $1,\ \sqrt{3}/2$")
        ax.axhline(np.sqrt(3) / 2, color="#934829", lw=0.85, ls=":")
        k = (7 - np.sqrt(33)) / 2
        us = (2 * k - 1) / (1 - k * k)
        gs = U(us) / us
        ax.plot(us * 100, gs, marker="o", color="#245581", ms=3.4, zorder=4)
        ax.annotate(r"$g_*\approx 1.0475$", xy=(us * 100, gs), xytext=(us * 100 - 15.5, 1.012),
                    fontsize=7.2, color="#292d35",
                    arrowprops=dict(arrowstyle="-", lw=0.55, color="#545862"))
        ax.set_xlabel("VUF $u$ (%)")
        ax.set_ylabel("LVUR / VUF")
        ax.set_xlim(0, 60)
        ax.set_ylim(0.69, 1.07)
        ax.legend(loc="lower left", ncol=1, handlelength=1.5, labelspacing=0.28)
        fig.savefig(HERE / "fig_envelopes.pdf")
        fig.savefig(HERE / "fig_envelopes.png", dpi=DPI)
        plt.close(fig)

print("ok")
