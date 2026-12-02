# Exact Conversion Between Line-Voltage Unbalance Rate and Voltage Unbalance Factor

Code, machine-checked Lean 4 proofs, and field-data reproduction scripts for the paper:

> **Exact Conversion Between Line-Voltage Unbalance Rate and Voltage Unbalance Factor: Sharp Decision Thresholds and a Lean 4 Formalization**
> Jiashuo Yan (School of Mechanical and Electrical Engineering, University of Electronic Science and Technology of China)

## Main Results

1. **Exact inverse interval (Theorem 1)**: For fundamental line-to-line voltages with `0 < LVUR = L < 1/2`, attainable values of `VUF = u < 1` form the closed interval `[u_-(L), u_+(L)]` in radical closed form. The minimum occurs at the one-low, two-equal line-voltage configuration `(1 - L, 1 + L/2, 1 + L/2)` (`u_-(L) < L`), and the maximum occurs when the three line magnitudes form an arithmetic progression `(1 - L, 1, 1 + L)`.
2. **Forward envelopes, elementary bounds, and universal multiplier (Theorems 2 and 3)**: At fixed `VUF = u`, `(sqrt(3)/2) * u / (1 + u^2) <= D(u) <= LVUR <= U(u) <= u * (1 + u / 4)`, with `sup_{0 < u < 1} LVUR / VUF = 1.047547...` attained at `u_* = 0.421535...`. Over `0 < u <= 5%`, `0.86487531 <= LVUR / VUF <= 1.01157315`.
3. **Sharp decision thresholds, meter extensions, and pooling (Corollaries 1 and 2)**: Outward-rounded LVUR thresholds for EN 50160 / IEC 61000-2-2 / GB/T 15543 (`1.3%, 2.0%, 2.6%, 4.0%`) and IEC 60034-1 (`1.0%, 1.5%`), two-stage ten-minute quadratic-mean pooling and secant certificates, a generalized sharp mean-coupled RMS and per-channel gain-mismatch bracket (`0 < eta_min <= eta_k <= eta_max`, `c = eta_max/eta_min`), quantitative comparison of NEMA MG 1 and IEC 60034-26 motor derating (`VUF <= 4.9433%` guarantees `LVUR <= 5%`), and multi-regime field validation across 36,004 continuous ten-cycle KIT PV-feeder windows (`10.5281/zenodo.16306034`) and 25,715 boundary-crossing PMU frames from the LBNL 480 V LV (`LBNL-ETA/pmu_event_library`) and GridGnosis 50 Hz (`10.5281/zenodo.20308780`) libraries.
4. **Lean 4 formalization**: 116 public theorems under `lean/` (`propext`, `Classical.choice`, `Quot.sound` only, zero `sorry`).

## Reproduction Commands

```sh
cd paper && python3 -B check_numbers.py && cd ..
python3 -B checks/r1.py
python3 -B checks/r2.py
PYTHONPATH=checks python3 -B checks/composition.py
python3 -B paper/harmonics.py
python3 -B casestudy/pmu_validation.py --lbnl <lbnl_dir> --gridgnosis <gridgnosis_dir>
bash lean/build.sh
```

## Lean 4 Clean-Room & Offline Build

The Lean formalization pins Lean `4.37.0-rc1` (`lean/lean-toolchain`) and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` directly in `lean/lakefile.toml` and `lean/lake-manifest.json` (also recorded in `results/lean.json`). On any clean machine with `elan` / `lake` installed:

```sh
cd lean && lake exe cache get && lake build && lake env lean Axioms.lean
```

Equivalently, run `bash lean/build.sh` (or `python3 -B checks/lean_verify.py`) from the repository root. For offline environments with an existing prebuilt Mathlib tree at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, pass `VUF_LEAN_PACKAGES=/path/to/mathlib4 bash lean/build.sh` (or point `VUF_LEAN_PACKAGES` to a project's `.lake/packages` directory containing `mathlib`).

## License

Code and formalization files are released under the MIT License (`LICENSE`). Field datasets are published separately under their original open-access licenses: KIT 25 kHz PV recordings on Zenodo (`https://doi.org/10.5281/zenodo.16306034`, CC BY 4.0), LBNL distribution μPMU events (`https://github.com/LBNL-ETA/pmu_event_library`), and GridGnosis PMU events on Zenodo (`https://doi.org/10.5281/zenodo.20308780`, CC BY 4.0).
