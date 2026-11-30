# Field validation across continuous LV waveforms and boundary-crossing PMUs

The two KIT 25 kHz recordings yielded **36,004 frequency-aligned ten-cycle windows**. Every window satisfied the exact fundamental LVUR–VUF envelope and the sharp mean-coupled RMS LVUR corollary. VUF ranged from **0.123% to 0.439%**. At the sample's 95th-percentile VUF limit of **0.377489%**, the fundamental and sharp RMS rules left **28.85%** and **49.44%** of windows undecidable, respectively (improving on 52.31% under mean-decoupled RMS bounds). In addition, `pmu_validation.py` evaluates Corollary 1 across **25,715 boundary-crossing synchronized PMU frames** from the LBNL 480 V LV μPMU event library (65 events, 9,097 frames, VUF up to 37.188%) and the GridGnosis 50 Hz substation event dataset (16 energized events, 16,618 frames, VUF up to 30.327%), confirming zero envelope violations and zero false certificates across all six Table 1 thresholds (`1.0%–4.0%`).

## Data and method

**Data citation.** Förstner, E., Maaß, H., Dughmosh, M., Mikut, R., Haefele, K.-H., Jakel, D., Bao, K., Jumar, R., Fotler, A., Kühnapfel, U., Hagenmeyer, V., Karlsruhe Institute of Technology, and Institute for Automation and applied Informatics (IAI). (2026). *Dataset on the Impact of a Photovoltaic Installation on Distribution Grid Voltage Waveform Distortions* [Data set]. Zenodo. Waveform-derived metrics and figures in this case study are adaptations of the original KIT recordings. [Dataset DOI](https://doi.org/10.5281/zenodo.16306034) · [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/)

The dataset README also identifies the companion publication by Förstner, Dughmosh, Mikut et al., *Photovoltaic system reduces grid voltage waveform distortions in the frequency range from 700 Hz to 1250 Hz*, International Journal of Electrical Power & Energy Systems 176, 111744 (2026), `https://doi.org/10.1016/j.ijepes.2026.111744`.

**Channel interpretation.** KIT's `ReadAndPlotWaveformData.m` identifies the first three channels as voltages and the remaining channels as line and neutral currents. The XML labels the voltage channels `La`, `Lb`, and `Lc`, and `processData.m` refers to the first voltage as phase 1. Across the first second of each file, the input channels had RMS magnitudes of 233.032–237.355 V. The differences had RMS magnitudes of 403.938–411.440 V. Together the labels and amplitudes support a phase-to-neutral interpretation for this LV supply. The analysis forms the instantaneous line voltages in cyclic order as $v_{ab}=v_a-v_b$, $v_{bc}=v_b-v_c$, and $v_{ca}=v_c-v_a$.

**Decoding and time.** The Python reader follows the version-3 branch of `edr_single_xml.m` and the scaling in `base64_decoding_fun_v3.m`. It decodes base64 to little-endian unsigned 16-bit samples and computes `((count / 65536) * 20 - offset) * scaleFactor` using each channel's offset and scale. Capture type 44 and the per-record channel tags identify the seven recorded channels. The parser reads each `EDR_RAW_DATA` record as a separate XML element because each hourly container has 59 closing root tags. The rounded system and acquisition clocks agree at every one-second boundary. PPS sample offsets and actual sample rates give the sample times. The maximum PPS sample-count and adjacent-block offset discrepancies are approximately $10^{-6}$ sample. The two UTC hours, 12:00–13:00 on 20 and 21 September 2024, each contain 3,600 consecutive records. There were no voltage samples at the ADC rails.

**Windowing and DFT.** A zero-phase 35–65 Hz band-pass filter on $v_{ab}$ locates rising zero crossings by linear interpolation. The corresponding unfiltered line waveforms run from each selected crossing to the tenth following crossing, with no overlap. A neighboring one-second record serves as a filter guard at internal processing boundaries. The outer 0.15 s of each recording and any remaining partial ten-cycle interval are excluded from windowing. All 7,200 source records were read, and 7,198 windows crossed one-second XML record boundaries. Full windows cover 3,599.517 s on 20 September and 3,599.651 s on 21 September. Per-window frequency is ten divided by the crossing-to-crossing duration and ranges from 49.957 to 50.061 Hz.

Each unfiltered window is sampled onto 5,200 equally spaced points via local four-point cubic interpolation. The tenth DFT bin is therefore evaluated at the estimated fundamental frequency. The three complex RMS phasors yield $u=|V_2|/|V_1|$ via symmetrical components. Fundamental LVUR uses their magnitudes. RMS LVUR uses all-bin RMS magnitudes, including DC. The DFT phasors sum to zero within $2.85\times10^{-13}$ V. A Heron-area calculation from the three fundamental magnitudes agrees with sequence-based VUF to within $1.35\times10^{-13}$ in ratio units. A native-grid sinusoid fit on 900 windows and a native-sample RMS calculation on all windows provide interpolation checks. The largest VUF difference in the fit comparison is 0.00055 percentage points. The largest coherent-grid versus native differences are 1.28 mV for a line RMS magnitude and 0.000194 percentage points for RMS LVUR.

**THD and the RMS premise.** THD-F is the root sum of squared DFT harmonic magnitudes from the second harmonic through the last integer harmonic strictly below the native Nyquist frequency, divided by the fundamental magnitude. The RMS corollary uses the largest of the three *broadband nonfundamental-to-fundamental ratios* in each window. This ratio includes DC and interharmonics as well as harmonics and is evaluated from the same DFT energy as the RMS magnitudes, giving $R_k^2=|V_{k,1}|^2(1+\tau_k^2)$. This is the all-nonfundamental definition specified by the corollary. Conventional THD-F is reported separately and was also tested as an empirical sensitivity.

**PV state.** The four inverter powers in `PVPower.csv` are time-stamped in Unix milliseconds. A 15 s interval is classified as PV on when all four are positive at both ends and PV off when all four are zero at both ends. A window is classified only when its whole duration lies in intervals of one state. Mixed inverter readings, transition intervals, and windows overlapping an ambiguous interval are unclassified. All windows contribute to the main analysis.

## Results

### Fundamental and RMS envelopes

| Check | Windows | Outside the bracket | Closest margin (ratio) |
|---|---:|---:|---:|
| $u_-(L_{\mathrm{fund}})\le u\le u_+(L_{\mathrm{fund}})$ | 36,004 | 0 | $1.109\times10^{-6}$ |
| Sharp RMS corollary bracket for $L_{\mathrm{fund}}$ using max. broadband ratio | 36,004 | 0 | $2.332\times10^{-4}$ |
| Sharp RMS corollary bracket followed by inverse-envelope conversion to VUF | 36,004 | 0 | $2.430\times10^{-4}$ |
| Sharp RMS bracket with max. conventional THD-F, empirical sensitivity | 36,004 | 0 | $2.322\times10^{-4}$ |

The absolute bracket tolerance is $10^{-12}$ in ratio units. The median and maximum of the largest line THD-F per window are 3.450% and 3.784%. The corresponding broadband values are 3.455% and 3.787%.

The observed ratio $u/L_{\mathrm{fund}}$ ranges from 1.00043 to 1.15098, with median 1.01940 and 5th–95th percentiles of 1.00363–1.04373. Its median position $(u-u_-)/(u_+-u_-)$ is 12.94% of the way from the lower to the upper VUF envelope. Of the 36,004 windows, 4,031 lie within the lowest 5% of that interval and two within the highest 5%. The manuscript's phase parameter is $\phi=\arg(V_2/V_1)$. Folding by the line-permutation symmetry gives $|\arg(e^{3\mathrm{i}\phi})|/3\in[0^\circ,60^\circ]$. The median folded angle is 10.99° and the range is 0.001°–36.44°. At these small VUF values, proximity to the lower envelope also occurs near 0° where the two smaller line magnitudes approach equality. The exact lower-envelope configuration has two larger magnitudes equal and occurs at 60°.

### Window decisions

For each VUF limit $V$, the fundamental rule uses $D(V)$ and $U(V)$ and the RMS rule uses the corresponding window-specific thresholds with the measured broadband bound. An undecidable RMS reading has neither certificate under the corollary. The naive decision compares LVUR directly to $V$. A false pass is a naive pass with measured VUF $>V$. The sample-derived limit is the pooled VUF at nearest rank 34,204, evaluated at its full precision.

| VUF limit | LVUR input | Guaranteed compliant | Proved violating | Undecidable | Naive errors (false pass / false fail) |
|---|---|---:|---:|---:|---:|
| 1.0% | Fundamental | 36,004 | 0 | 0 | 0 / 0 |
| 1.0% | RMS | 36,004 | 0 | 0 | 0 / 0 |
| 1.3% | Fundamental | 36,004 | 0 | 0 | 0 / 0 |
| 1.3% | RMS | 36,004 | 0 | 0 | 0 / 0 |
| 2.0% | Fundamental | 36,004 | 0 | 0 | 0 / 0 |
| 2.0% | RMS | 36,004 | 0 | 0 | 0 / 0 |
| 0.377489% (sample P95) | Fundamental | 24,793 | 823 | 10,388 (28.85%) | 945 / 0 |
| 0.377489% (sample P95) | Sharp RMS | 18,156 | 48 | 17,800 (49.44%) | 258 / 155 |

At the sample P95 limit, 1,800 windows exceeded the limit by direct VUF measurement. The naive fundamental rule falsely passed 945 of them (52.5%). The sharp RMS rule reduces undecidable windows from 52.31% (5 proved violating) under mean-decoupled bounds to 49.44% (48 proved violating). Across all four limits, every certificate agreed with the directly calculated VUF.

### PV on and off

The decision columns use the same pooled P95 limit on both days. THD-F is the median of the maximum across the three line voltages in each window. At each of the three fixed limits, the undecidable fraction was zero for both LVUR inputs and all PV states.

| Recording | PV state | Windows | Median VUF (%) | Median max. THD-F (%) | Fundamental undecidable | Sharp RMS undecidable |
|---|---|---:|---:|---:|---:|---:|
| Pooled | On | 15,590 | 0.238 | 3.522 | 2,370 (15.20%) | 7,389 (47.40%) |
| Pooled | Off | 17,618 | 0.289 | 3.412 | 6,941 (39.40%) | 8,841 (50.18%) |
| Pooled | Unclassified | 2,796 | 0.318 | 3.365 | 1,077 (38.52%) | 1,570 (56.15%) |
| 20 Sep. | On | 7,643 | 0.321 | 3.454 | 2,370 (31.01%) | 7,375 (96.49%) |
| 20 Sep. | Off | 8,771 | 0.362 | 3.323 | 6,940 (79.12%) | 8,713 (99.34%) |
| 21 Sep. | On | 7,947 | 0.210 | 3.553 | 0 (0.00%) | 14 (0.18%) |
| 21 Sep. | Off | 8,847 | 0.239 | 3.465 | 1 (0.01%) | 128 (1.45%) |

On both days, the PV-on windows had lower median VUF and higher median maximum THD-F. The large difference in undecidable fractions between days also reflects the first day's higher VUF relative to the pooled limit.

### Ten-minute values

Each window is assigned by its midpoint to a half-open UTC ten-minute bin. Following the quadratic aggregation approach used in power quality, each scalar index $x$ is pooled as $\sqrt{\sum_j x_j^2/n}$ with equal window weights. This is done separately for the VUF ratios, the two LVUR ratios, and the maximum THD-F per window. The JSON also contains the quadratic mean of each line's THD-F and fundamental and full-band magnitudes, the LVUR recalculated from those aggregated magnitudes, and the ratio of the quadratic means of the sequence magnitudes. These are distinct estimands.

| Bin start (UTC) | Windows | VUF (%) | Fundamental LVUR (%) | RMS LVUR (%) | Max. THD-F (%) |
|---|---:|---:|---:|---:|---:|
| 20 Sep. 12:00 | 3,000 | 0.3246 | 0.3186 | 0.3273 | 3.4250 |
| 20 Sep. 12:10 | 3,000 | 0.3425 | 0.3350 | 0.3444 | 3.5071 |
| 20 Sep. 12:20 | 3,001 | 0.3314 | 0.3259 | 0.3348 | 3.4576 |
| 20 Sep. 12:30 | 3,000 | 0.3526 | 0.3428 | 0.3502 | 3.2645 |
| 20 Sep. 12:40 | 3,000 | 0.3525 | 0.3430 | 0.3503 | 3.2865 |
| 20 Sep. 12:50 | 2,998 | 0.3643 | 0.3578 | 0.3656 | 3.2914 |
| 21 Sep. 12:00 | 3,001 | 0.2387 | 0.2342 | 0.2459 | 3.4964 |
| 21 Sep. 12:10 | 3,002 | 0.2317 | 0.2269 | 0.2389 | 3.5644 |
| 21 Sep. 12:20 | 3,001 | 0.2194 | 0.2137 | 0.2258 | 3.5565 |
| 21 Sep. 12:30 | 3,001 | 0.2170 | 0.2135 | 0.2256 | 3.5591 |
| 21 Sep. 12:40 | 3,001 | 0.2204 | 0.2161 | 0.2274 | 3.4591 |
| 21 Sep. 12:50 | 2,999 | 0.2264 | 0.2226 | 0.2326 | 3.3017 |

The guaranteed interval for quadratic-mean VUF is the interval between the quadratic means of the windowwise lower and upper endpoints. It enclosed the measured aggregate VUF in all 12 bins. Inserting quadratic-mean LVUR directly into the window formulas also enclosed the VUF in these 12 bins. The two operations can differ in general. For an analytical example, take windows with LVURs of 0.12% and 0.44%, each at its exact upper VUF endpoint. Quadratic-mean VUF is then 0.372384514%, while the upper envelope at quadratic-mean LVUR is 0.372382478%. The `analytical_aggregation_example` entry in the JSON records both endpoint cases. For a guarantee on separately pooled ratios, apply the window bounds before pooling.

## Boundary-crossing PMU validation (LBNL and GridGnosis)

To evaluate Corollary 1 directly across the six standard limits (`1.0%, 1.3%, 1.5%, 2.0%, 2.6%, 4.0%`), `pmu_validation.py` processes two open-access synchronized-phasor libraries and writes [pmu_summary.json](results/pmu_summary.json):

- **LBNL 480 V LV μPMU Event Library** (`https://github.com/LBNL-ETA/pmu_event_library`): 65 events, 9,097 frames at 120 Hz, VUF `0.001%–37.188%`, `max |VUF - LVUR| = 5.453` pp, 231 frames (2.54%) with `LVUR > VUF`, zero envelope violations, zero false certificates; at 2.0%, 849 exceedances, 24 (0.26%) undecidable, 13 naive false passes; at 2.6% and 4.0%, both false passes and false fails (`6/1` and `5/2`).
- **GridGnosis 50 Hz Substation PMU Dataset** (`https://doi.org/10.5281/zenodo.20308780`, CC BY 4.0): 16 energized events across six 132 kV Cyprus substations, 16,618 valid frames at 50 Hz, VUF `0.067%–30.327%`, `max |VUF - LVUR| = 1.323` pp, 341 frames (2.05%) with `LVUR > VUF`, zero envelope violations, zero false certificates (`1, 5, 2, 1` naive false passes at `1.0%–2.0%`).

## Figures and reproduction

- [LVUR–VUF envelopes and PMU boundary validation (PDF)](figures/lvur_vuf_envelopes.pdf) · [PNG](figures/lvur_vuf_envelopes.png). Panel (a) shows all 36,004 KIT ten-cycle windows against the exact envelopes and sample p95 boundary (`0.3775%`). Panel (b) shows the LBNL and GridGnosis PMU frames crossing the 2% VUF limit with the shaded undecidable band `(1.7316%, 2.0098%]` and all 14 naive false-pass markers.
- [VUF and THD-F by PV state (PDF)](figures/vuf_thd_pv_timeseries.pdf) · [PNG](figures/vuf_thd_pv_timeseries.png). The curves show quadratic means of window VUF and of window maximum THD-F in UTC 15 s bins. Hatching marks PV on, gray marks PV off, and white gaps in the shading mark unclassified intervals.

From the project root, using the environment that contains NumPy, SciPy, and Matplotlib:

```sh
python3 -B casestudy/analyze.py
python3 -B casestudy/summarize.py
python3 -B casestudy/pmu_validation.py --lbnl <lbnl_dir> --gridgnosis <gridgnosis_dir> --points-out <points.npz>
python3 -B casestudy/plot.py --pmu-points <points.npz>
```

The KIT waveform pass took about 40 s before JSON serialization and used about 215 MB of peak resident memory on the reference run. [summary.json](results/summary.json) and [pmu_summary.json](results/pmu_summary.json) contain all test counts, threshold and PV results, and aggregate values. Ratios in JSON are fractions. [figure_exports.json](results/figure_exports.json) records the 6.85 in scatter export width and 450 dpi PNG setting.

## Field data summary

Across 36,004 KIT ten-cycle windows (0.123%–0.439% VUF) and 25,715 boundary-crossing field PMU frames (0.001%–37.188% VUF), every window and frame satisfies the exact Theorem 1 envelope (and, for KIT, the sharp Corollary 2 RMS bracket) with zero false certificates across all thresholds, while naive LVUR substitution commits 945 false passes at the KIT sample p95 limit and 14 false passes at the 2.0% PMU limit (plus both false passes and false fails at 2.6% and 4.0% in LBNL).

## Limitations

The KIT waveforms cover two midday hours at one site with low unbalance (0.123%–0.439% VUF), while the LBNL and GridGnosis PMU libraries are event-triggered disturbance recordings rather than continuous one-week logs; they therefore validate single-frame certification across real 1%–4% threshold crossings rather than multi-week EN 50160 compliance. The sharp RMS certificate presumes a valid distortion or gain-mismatch bound `c`. The UTC aggregation follows the quadratic principle of IEC 61000-4-30; a full standards-conformity assessment additionally requires instrument class, synchronization, flagging, and one-week observation procedures.
