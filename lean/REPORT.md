# Lean verification of the LVUR–VUF bounds

For a fundamental voltage-unbalance factor $0<u<1$, the attainable LVUR values are exactly $[D(u),U(u)]$. The lower envelope of $\mathrm{LVUR}/\mathrm{VUF}$ is $D(u)/u$. Equality holds exactly when the three line magnitudes, in sorted order, form an arithmetic progression. Both envelopes and all their equality angles are proved from the original definitions of `mag` and `lvur`.

For a fixed positive LVUR $L<1/2$, the attainable VUF interval is $[u_-(L),u_+(L)]$. Both endpoints have actual voltage-angle witnesses. At $1/2\le L<1$, the interval is $[u_-(L),1)$. The lower endpoint is attainable, and for every $\varepsilon>0$ a realization exists with $1-\varepsilon<u<1$. Every interval assertion quantifies over the possible interior values as well.

## Correspondence with the derivations

The names below belong to the `VUFBounds` namespace. The derivation results use the numbering in [derivations.md](../derivations.md). The engineering rows follow Section 4 of the [manuscript](../paper/manuscript.tex).

| Paper result | Machine-checked statement and Lean names |
|---|---|
| Line sequences and sector | The three complex line phasors sum to zero and have the prescribed magnitudes. Cyclic phase-to-line differences preserve VUF, and complex conjugation interchanges the two sequences. Reflection and integral shifts by $2\pi/3$ reduce every angle to the closed fundamental sector. See `zero_sequence_free`, `phasor_magnitudes`, `cyclic_line_ratio`, `conjugation_reciprocal`, `sector_representative`, `lvur_of_representative`, and `sector_order`. |
| Lemma 1, (1) | `heron_beta` identifies the squared Heron invariant with $3-6\beta$. `phasor_area_invariant` computes actual triangle area using the determinant of two complex line phasors. `sum_magnitude_sq`, `magnitude_invariant`, and `from_magnitudes` give the forward and inverse identities. `triangle_realization` constructs an angle and a positive scale for **every** strict non-equilateral triangle with the indicated dominant sequence. `equilateral_case` handles balance. |
| Lemma 2, (2)–(5) | `ordered_shape_data` and `normalized_invariant` give the signed deviation and side-difference coordinates. `reduced_strictAnti` proves strict decrease in the nonnegative side difference. For sorted sides $a\ge b\ge c$, `ordered_max_shape` characterizes the maximum by $a=b$, and `ordered_min_shape` characterizes the minimum for $L<1/2$ by $2b=a+c$. `negative_family` identifies the LVUR and strict triangle cutoff. `negative_family_range` proves that this one family fills the complete squared-invariant range, including the open cutoff at zero. |
| Theorem 3, (6) | `inverse_closed` and `inverse_half_open` are equivalences with existence of an angle producing the given LVUR. `inverse_endpoints` proves strict separation and gives a realizing angle for each endpoint at the given reading. `half_open_sharp` proves attainability and arbitrary approach to the open cap. `inverse_stable_min` and `inverse_stable_max` verify the rationalized numerical formulas. `balance_iff` and `reading_lt_one` cover zero and out-of-range readings. |
| Theorem 4, (7)–(8) | `upper_bound` and `upper_attained` give $U/u$. `lower_root` verifies the explicit radical $D$. `lower_bound`, `lower_attained_sector`, and `lower_iff_progression` prove the sharp lower ratio, its attainment, and its equality criterion for arbitrary angles. `forward_interval` proves that every intermediate reading occurs. |
| Theorem 4, (9) | `min_angle_attained` verifies the explicit arccosine angle in the sector. `lower_equality_angles` gives exactly $\pm\phi_*(u)+2\pi k/3$. `upper_equality_angles` gives exactly $\pi/3+2\pi k/3$. Both are equivalences for all real angles. |
| Theorem 4, (10) and limiting statements | `lower_certificate` proves $D(u)\ge(\sqrt3/2)u/(1+u^2)$ and `upper_certificate` proves $U(u)\le u(1+u/4)$ on $(0,1)$. `lower_strictMono`, `uPlus_over_L_strictMono`, `lower_gain_decreases`, `lower_gain_at_balance`, `lower_gain_at_one`, and `min_angle_at_balance` establish the monotonicities and the limits $\sqrt3/2$, $1/2$, and $\pi/6$. |
| Theorem 5, (11) | `gain_parameter`, `k_parameter_interval`, `k_parameter_onto`, and `kOf_increasing` give the exact change of variable and its domain. `kGain_derivative`, `kGain_increasing`, and `kGain_decreasing` verify the derivative and its sign on either side of the unique optimum. `exact_universal_multiplier` bounds every raw angle, and `universal_multiplier_attained` attains that constant at $u_*,\pi/3$. `optimum_decimals` encloses the stated optimum and gain. `operating_gain_increases` and `five_percent_band` verify the operating-range monotonicity and the paper's outward-rounded band $0.86487531\le L/u\le1.01157315$. |
| Section 4, Corollary 1 & Table 1 | For $0<V<1$ and an actual line configuration with $0\le u<1$, `corollary1_compliance` proves both decisions. For $D(V)<L\le U(V)$, `corollary1_ambiguity` constructs configurations with the same LVUR, one at $u_-(L)\le V$ and another at $V<u<1$. `table1_thresholds` verifies all twelve outward-rounded cutoffs in Table 1 (`1.0%, 1.3%, 1.5%, 2.0%, 2.6%, 4.0%`). |
| Section 4, rounded readings | `rounded_readings` gives an equivalence between existence of an angle satisfying the absolute error bound and membership in the closed inverse interval. It includes balance, zero error, and both endpoints. `rounded_readings_half_open` gives the exact interval when the upper edge of the error window reaches $1/2$. |
| Section 4, Corollary 2 (sharp RMS & gain mismatch) | `corollary2_rms` proves both sharp mean-coupled fractional-linear inequalities of (eq:rms), including the zero floor, for $r_i=m_i s_i$ with $0<a\le s_i\le b$ and $c=b/a\ge1$. `corollary2_rms_upper_attained` verifies strict-triangle upper attainment with channel factors $(a,b,b)$ whenever $L_{\rm hi}<1/2$ (the time-domain harmonic-closure waveform realization is analytical in Section 4.2). |
| Section 4, NEMA 5% ceiling | `nema_five_percent` proves $u\le u_-(0.05)$ if and only if every angle gives LVUR at most 5%, including at balance and at the exact cutoff. |
| Section 4, two-stage pooling & 95% assessment | `pooling_rms_certificate` proves quadratic-mean pooling of windowwise $u_+(L_j)$, `pooling_chord_certificate` proves the peak-chord secant bound $(u_+(L_{\max})/L_{\max})L_{\rm agg}$ via `uPlus_over_L_strictMono`, and `pooling_direct_D_counterexample` proves that substituting $L_{\rm agg}$ directly into $D(0.02)$ is unsafe. `compliance_95_percent` transfers the 95% count from LVUR to VUF on paired configurations using $95n\le 100k$. |
| Corollary 11, (21) | `dft_line_interval` quantifies over actual complex true sequence pairs $P,Q$ for arbitrary fixed $A,B$ with $\lvert B\rvert<\lvert A\rvert$. It forms the scalar reading from the line magnitudes of the **mixed channels**. Its equivalence gives both endpoints, every interior value, true balance where attainable, and the open cap when $q=1$. `inverse_channels`, `inverse_rotation`, `rotation_range`, `phase_interval`, `composed_interval`, and `measured_true_interval` give the inverse map, the effect of the unknown common rotation, and the scalar projection. The corollary takes the two-channel measurement equation as its input. The DFT derivation of $A,B$ from samples and the 10-cycle example's numerical leakage belong to R2 and are outside this formalization. |

## Conditions on Section 4 guarantees

- **Exact thresholds.** At $L=U(V)$ the compliant configuration has $u=V$. Strict increase of $U$ rules out $u<V$ at this reading. The ambiguity band is $(D(V),U(V)]$ using the exact envelopes. For $V=2\%$, the attainable reading $L=2.00975\%$ lies inside the printed band but exceeds $U(0.02)$, so every realization violates the limit. Likewise, $u=4.94335\%$ exceeds the printed NEMA cutoff of $4.9433\%$ and still guarantees LVUR at most 5%, by `five_percent_reading` and `nema_five_percent`.
- **Rounding.** Let $a=L-\delta$, $b=L+\delta$ and $\delta\ge0$. For $0\le a\le b<1/2$, the attainable set is $[u_-(a),u_+(b)]$. For $0\le a<1$ and $b\ge1/2$, it is $[u_-(a),1)$. For example, $L=1/2$ and $\delta=0$ already give an unattained supremum. A window extending below zero must first be intersected with the physical reading domain $[0,1)$.
- **Statistical interpretation.** Each counted LVUR must come from the same fundamental line configuration as its corresponding VUF. If an aggregation procedure is used, its outputs need this pointwise correspondence or an independent proof of the same implication. For a nonempty list the count implies the nearest-rank empirical 95th percentile is at most $V$. Interpolated percentiles can differ. With nineteen balanced entries and one at $u=0.8$, nineteen of twenty pass $V=0.02$, while linear interpolation at rank $1+19(0.95)$ gives $0.04$.

## Two counterexamples

- `exists_LVUR_gt_VUF` constructs a zero-sequence-free line triple with $P=1$, $u=5/16$, and $\phi=\pi/3$. Its magnitudes are $19/16,19/16,11/16$, so $L=16/49>5/16$.
- `exists_VUF_gt_two_div_sqrt_three_LVUR` constructs a zero-sequence-free AP triple at $u=1/2$ with $u>(2/\sqrt3)L$. The separate theorem `two_percent_counterexample` gives a witness at exactly $L=0.02$ and $u=u_+(0.02)$. It also checks the strict multiplier violation directly.

## Verified rational enclosures

The following rational enclosures for the endpoints of Theorem 3 at LVUR $= 2, 5, 10, 20\%$ were proved in Lean by eliminating square roots and comparing exact rationals. All entries are in percent.

| LVUR | Enclosure of lower VUF endpoint | Enclosure of upper VUF endpoint | Lean theorem |
|---:|---:|---:|---|
| 2 | [1.99039029, 1.99039030] | [2.31005595, 2.31005596] | `two_percent_reading` |
| 5 | [4.94338657, 4.94338658] | [5.78378003, 5.78378004] | `five_percent_reading` |
| 10 | [9.79456230, 9.79456231] | [11.63053947, 11.63053948] | `ten_percent_reading` |
| 20 | [19.32295650, 19.32295651] | [23.80885689, 23.80885690] | `twenty_percent_reading` |

## Reproduction and axioms

From the project root, run `bash lean/build.sh`. The script uses the pinned Lean toolchain (`lean/lean-toolchain`, `Lean 4.37.0-rc1`) and a matching prebuilt Mathlib package tree at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (either under `lean/.lake/packages` or via `VUF_LEAN_PACKAGES`). On a clean environment, check out `mathlib4` at commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, run `lake exe cache get`, and pass `VUF_LEAN_PACKAGES=/path/to/mathlib4 bash lean/build.sh` (downstream `.lake/packages` directories containing `mathlib` are also supported). The final build step runs [Axioms.lean](Axioms.lean), which requests the transitive axioms of every public theorem individually.

The offline build completed successfully with Lean 4.37.0-rc1. Each of the 116 public theorems depends on exactly `propext`, `Classical.choice`, and `Quot.sound`.

<details>
<summary>Lean output for all 116 declarations</summary>

```text
'VUFBounds.ap_sides' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sector_min_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.min_angle_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_equality_angles' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.reduced_top_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sector_max_angle' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_equality_angles' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_stable_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_stable_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.uPlus_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.uPlus_over_L_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_gain_decreases' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.dft_line_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.phase_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.composed_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.corollary1_compliance' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.corollary1_ambiguity' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.rounded_readings' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.rounded_readings_half_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.corollary2_rms' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.corollary2_rms_upper_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.nema_five_percent' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.compliance_95_percent' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.pooling_rms_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.pooling_chord_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.pooling_direct_D_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_lt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sector_lower_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_attained_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.forward_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_iff_progression' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.reduced_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.negative_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.negative_family_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.ordered_max_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.ordered_min_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.highH_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lowH_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.fromH_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_half_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.balance_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.reading_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.half_open_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_gain_at_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lower_gain_at_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.min_angle_at_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.cis_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_channels' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.inverse_rotation' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.rotation_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.measured_true_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.gain_parameter' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.gain_at_star' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.exact_universal_multiplier' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.universal_multiplier_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.kGain_derivative' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.kGain_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.kGain_decreasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.kOf_increasing' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.operating_gain_increases' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.five_percent_band' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.k_parameter_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.k_parameter_onto' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.optimum_decimals' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.zero_sequence_free' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.negSeq_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.phasor_magnitudes' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lineLVUR_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.exists_LVUR_gt_VUF' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.exists_VUF_gt_two_div_sqrt_three_LVUR' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.omega_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.cyclic_line_ratio' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.conjugation_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.two_percent_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.five_percent_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.ten_percent_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.twenty_percent_reading' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.table1_thresholds' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.two_percent_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.hRatio_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lvur_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lvur_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sector_representative' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.lvur_of_representative' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sector_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.mid_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.last_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.sum_magnitude_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.continuous_lvur' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.residual_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.reduced_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.ordered_shape_data' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.ordered_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.heron_beta' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.from_magnitudes' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.triangle_realization' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.equilateral_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.phasor_area_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.reduced_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.magnitude_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.magnitude_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.magnitude_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.upper_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.topShape_strictAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
'VUFBounds.normalized_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
