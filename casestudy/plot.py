"""Render the single-column PDF and PNG figures from the JSON and PMU results."""

import argparse
import json
import math
import os
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"
FIGURES = HERE / "figures"
WIDTH_IN = 6.85
DPI = 450
COLORS = ("#245581", "#974879")
STATES = {
    "off": {"facecolor": "#ececef", "edgecolor": "none"},
    "on": {"facecolor": "#d9e9e4", "edgecolor": "#a6c4bb", "hatch": "///", "linewidth": 0},
    "unclassified": {"facecolor": "white", "edgecolor": "#bdbdbd", "linewidth": 0.4},
}


def export(fig, name):
    for fmt in ("pdf", "png"):
        fig.savefig(FIGURES / f"{name}.{fmt}", dpi=DPI)


def scatter(plt, Line2D, reports, windows, pmu_points, u_minus, u_plus):
    fig, (panel_a, panel_b) = plt.subplots(
        1, 2, figsize=(WIDTH_IN, 2.75), gridspec_kw={"width_ratios": [1.0, 1.05]}, layout="constrained"
    )
    columns = windows["columns"]
    ix, iy = (columns.index(key) for key in ("lvur_fund", "vuf"))
    p = [100 * np.asarray(rec["windows"])[:, [ix, iy]] for rec in windows["recordings"]]
    both = np.concatenate(p)

    # Panel (a): Continuous 25 kHz KIT PV feeder (36,004 windows) with sample p95 reference
    span_a = [max(0.0, both[:, 0].min() - 0.016), both[:, 0].max() + 0.014]
    lv_a = np.linspace(*span_a, 650)
    lo_a, hi_a = (100 * func(lv_a / 100) for func in (u_minus, u_plus))
    panel_a.fill_between(lv_a, lo_a, hi_a, color="#ebedf2", linewidth=0)
    panel_a.plot(lv_a, lo_a, color="#292d35", linewidth=0.9)
    panel_a.plot(lv_a, hi_a, color="#292d35", linewidth=0.9)
    for i, values in enumerate(p):
        panel_a.scatter(*values.T, s=1.6, marker=("o", "x")[i],
                        color=COLORS[i], alpha=0.38, linewidths=0 if i == 0 else 0.35, rasterized=True)
    p95_lim = reports["pooled"]["compliance"]["observed_p95"]
    v95 = 100 * p95_lim["limit"]
    d95 = 100 * p95_lim["fund_thresholds"]["compliant_max"]
    u95 = 100 * p95_lim["fund_thresholds"]["violating_above"]
    panel_a.axhline(v95, color="#545862", lw=0.75, ls="-", alpha=0.85)
    panel_a.axvline(d95, color="#246e5f", lw=0.85, ls="--", alpha=0.85)
    panel_a.axvline(u95, color="#934829", lw=0.85, ls=":", alpha=0.9)
    panel_a.text(span_a[0] + 0.008, v95 + 0.012, f"Sample p95 ({v95:.4f}%)", color="#3c4049", size=7.0)
    panel_a.set(
        xlim=span_a,
        ylim=(max(0.0, both[:, 1].min() - 0.018), max(both[:, 1].max() + 0.045, 0.49)),
        xlabel="Fundamental LVUR (%)",
        ylabel="VUF (%)",
    )
    panel_a.set_title("(a) Continuous 25 kHz PV feeder (KIT, 36,004 windows)", loc="left", fontweight="bold")
    panel_a.legend(handles=[
        Line2D([], [], ls="", marker=("o", "x")[i], markersize=3.5, color=color,
               label=f'{int(rec["qa"]["start_utc"][8:10])} Sep.')
        for i, (rec, color) in enumerate(zip(reports["recordings"], COLORS))
    ], loc="upper left", ncols=2, columnspacing=1.0, handletextpad=0.3, handlelength=1.0)

    # Panel (b): Boundary-crossing field PMUs (LBNL 480 V LV + GridGnosis 50 Hz substations) across 2% boundary
    limit2 = reports["pooled"]["compliance"]["2%"]
    v2 = 100 * limit2["limit"]
    d2 = 100 * limit2["fund_thresholds"]["compliant_max"]
    u2 = 100 * limit2["fund_thresholds"]["violating_above"]
    d2_disp = math.floor(d2 * 10_000) / 10_000
    u2_disp = math.ceil(u2 * 10_000) / 10_000

    span_b = [0.0, 3.05]
    lv_b = np.linspace(*span_b, 650)
    lo_b, hi_b = (100 * func(lv_b / 100) for func in (u_minus, u_plus))
    panel_b.axvspan(d2, u2, color="#f7ebd8", alpha=0.58, linewidth=0, zorder=0)
    panel_b.fill_between(lv_b, lo_b, hi_b, color="#ebedf2", linewidth=0, zorder=1)
    panel_b.plot(lv_b, lo_b, color="#292d35", linewidth=0.9, zorder=2)
    panel_b.plot(lv_b, hi_b, color="#292d35", linewidth=0.9, zorder=2)

    if pmu_points is not None:
        l_l, l_v = 100 * pmu_points["lbnl_lvur"], 100 * pmu_points["lbnl_vuf"]
        g_l, g_v = 100 * pmu_points["gg_lvur"], 100 * pmu_points["gg_vuf"]
        ml = (l_l <= span_b[1]) & (l_v <= 3.65)
        mg = (g_l <= span_b[1]) & (g_v <= 3.65)
        fp_l = (l_l <= 2.0) & (l_v > 2.0)
        fp_g = (g_l <= 2.0) & (g_v > 2.0)
        panel_b.scatter(g_l[mg & ~fp_g], g_v[mg & ~fp_g], s=5.0, marker="x",
                        color="#974879", alpha=0.55, linewidths=0.45, rasterized=True, zorder=3)
        panel_b.scatter(l_l[ml & ~fp_l], l_v[ml & ~fp_l], s=5.5, marker="o",
                        color="#245581", alpha=0.55, linewidths=0, rasterized=True, zorder=3.5)
        fp_all_l = np.concatenate([l_l[fp_l], g_l[fp_g]])
        fp_all_v = np.concatenate([l_v[fp_l], g_v[fp_g]])
        panel_b.scatter(fp_all_l, fp_all_v, s=18.0, marker="D",
                        facecolor="#c43c29", edgecolor="white", linewidths=0.35, zorder=5)
        panel_b.legend(handles=[
            Line2D([], [], ls="", marker="o", markersize=3.5, color="#245581", label="LBNL 480 V LV"),
            Line2D([], [], ls="", marker="x", markersize=3.7, color="#974879", label="GridGnosis 50 Hz"),
            Line2D([], [], ls="", marker="D", markersize=3.8, markerfacecolor="#c43c29",
                   markeredgecolor="white", markeredgewidth=0.35, label=f"Naive false pass ({len(fp_all_l)})"),
        ], loc="upper left", ncols=1, handletextpad=0.35, handlelength=1.1, labelspacing=0.28)

    panel_b.axhline(v2, color="#545862", lw=0.85, ls="-", zorder=2.5)
    panel_b.axvline(d2, color="#246e5f", lw=0.95, ls="--", zorder=2.5)
    panel_b.axvline(u2, color="#934829", lw=0.95, ls=":", zorder=2.5)
    panel_b.text(0.08, v2 + 0.09, "2% VUF limit", color="#3c4049", size=7.2)
    panel_b.text(d2 - 0.06, 0.22, f"{d2_disp:.4f}%", ha="right", color="#246e5f", size=7.0)
    panel_b.text(u2 + 0.06, 0.22, f"{u2_disp:.4f}%", ha="left", color="#934829", size=7.0)
    panel_b.set(xlim=span_b, ylim=(0.0, 3.62), xlabel="Fundamental LVUR (%)", ylabel="VUF (%)")
    panel_b.set_title("(b) Boundary-crossing PMUs across the 2% limit", loc="left", fontweight="bold")

    export(fig, "lvur_vuf_envelopes")
    plt.close(fig)


def time_series(plt, Patch, reports):
    fig, axes = plt.subplots(
        2, 2, figsize=(3.4, 2.96), sharex=True, sharey="row",
        gridspec_kw={"hspace": 0.10, "wspace": 0.20},
    )
    fig.subplots_adjust(left=0.17, right=0.95, bottom=0.25, top=0.91)
    step = reports["method"]["pv_step_s"]
    for col, rec in enumerate(reports["recordings"]):
        bins = rec["utc_15_s"]
        x = np.array([row["offset_s"] for row in bins] + [bins[-1]["offset_s"] + step]) / 60
        classes = [row["pv"] for row in bins]
        cuts = [0, *[i for i in range(1, len(classes)) if classes[i] != classes[i - 1]], len(classes)]
        for row, (key, color) in enumerate((("vuf", "#245581"), ("thdf_max", "#974879"))):
            ax = axes[row, col]
            for low, high in zip(cuts[:-1], cuts[1:]):
                if classes[low] != "unclassified":
                    ax.axvspan(x[low], x[high], zorder=0, **STATES[classes[low]])
            y = np.ma.masked_invalid([100 * item.get(key, np.nan) for item in bins])
            ax.stairs(y.filled(np.nan), x, baseline=None, color=color, linewidth=0.8)
            labels = [bins[0]["start_utc"][11:16], bins[len(bins) // 2]["start_utc"][11:16],
                      bins[-1]["end_utc_exclusive"][11:16]]
            ax.set(xlim=(0, x[-1]), xticks=[0, x[-1] / 2, x[-1]], xticklabels=labels)
            ax.tick_params(axis="x", labelsize=6.6)
        day = int(rec["qa"]["start_utc"][8:10])
        axes[0, col].set_title(f"{day} September", fontweight="bold")
    axes[0, 0].set_ylabel("VUF (%)")
    axes[1, 0].set_ylabel("Max. THD-F (%)")
    fig.text(0.57, 0.13, "Time (UTC)", ha="center")
    fig.legend(
        handles=[Patch(label=label, **STATES[state]) for label, state in (
            ("PV on", "on"), ("PV off", "off"), ("Unclassified", "unclassified"),
        )],
        loc="lower center", bbox_to_anchor=(0.54, 0.015), ncols=3, columnspacing=1, handletextpad=0.4,
    )
    export(fig, "vuf_thd_pv_timeseries")
    plt.close(fig)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--windows", type=Path, default=RESULTS / "windows.json")
    ap.add_argument("--pmu-points", type=Path, default=None)
    args = ap.parse_args()

    FIGURES.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=HERE, prefix=".mpl-") as cache:
        os.environ["MPLCONFIGDIR"] = cache
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        from matplotlib.lines import Line2D
        from matplotlib.patches import Patch

        from summarize import u_minus, u_plus

        reports = json.loads((RESULTS / "summary.json").read_bytes())
        windows = json.loads(args.windows.read_bytes())
        pmu_points = np.load(args.pmu_points) if args.pmu_points and args.pmu_points.exists() else None
        with plt.rc_context({
            "font.family": "serif", "font.serif": ["STIXGeneral", "DejaVu Serif"],
            "mathtext.fontset": "stix", "font.size": 8.2, "axes.titlesize": 8.2,
            "axes.linewidth": 0.55, "axes.spines.right": False, "axes.spines.top": False,
            "xtick.labelsize": 7.2, "ytick.labelsize": 7.2,
            "xtick.major.width": 0.55, "ytick.major.width": 0.55,
            "xtick.major.size": 2.6, "ytick.major.size": 2.6,
            "legend.frameon": False, "legend.fontsize": 6.7, "pdf.fonttype": 42,
            "savefig.facecolor": "white",
        }):
            scatter(plt, Line2D, reports, windows, pmu_points, u_minus, u_plus)
            time_series(plt, Patch, reports)
        meta = {
            "width_in": WIDTH_IN, "png_dpi": DPI, "matplotlib": matplotlib.__version__,
            "figures": sorted(file.name for file in FIGURES.iterdir() if file.suffix in {".pdf", ".png"}),
        }
        (RESULTS / "figure_exports.json").write_text(json.dumps(meta, indent=2) + "\n")


if __name__ == "__main__":
    main()
