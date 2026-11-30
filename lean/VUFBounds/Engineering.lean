import VUFBounds.Certificates

noncomputable section
namespace VUFBounds

private theorem zero_envelopes : lower 0 = 0 ∧ upper 0 = 0 := by
  norm_num [lower, hRatio, upper, s]

private theorem physical_bounds {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (φ : ℝ) :
    lower u ≤ lvur u φ ∧ lvur u φ ≤ upper u := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [(balance_iff le_rfl hu1 φ).2 rfl, zero_envelopes.1, zero_envelopes.2]
    exact ⟨le_rfl, le_rfl⟩
  · exact (forward_interval h hu1).mp ⟨φ, rfl⟩

private theorem lower_increasing : StrictMonoOn lower (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rcases hx.1.eq_or_lt with h | h
  · subst x
    rw [zero_envelopes.1]
    exact (lower_root hxy hy.2).1
  · exact lower_strictMono h hxy hy.2

private theorem upper_increasing : StrictMonoOn upper (Set.Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx₀, hx₁⟩ := hx
  obtain ⟨hy₀, hy₁⟩ := hy
  have hsx : 0 < s x := Real.sqrt_pos.2 (by positivity)
  have hsy : 0 < s y := Real.sqrt_pos.2 (by positivity)
  have hs : s x < s y := Real.sqrt_lt_sqrt (by positivity)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hxy.le) (add_nonneg hy₀ hx₀)])
  unfold upper
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  linarith only [mul_lt_mul_of_pos_right hs (sub_pos.mpr hx₁),
    mul_lt_mul_of_pos_right hxy hsx]

private theorem ratio_at_inverse {h : ℝ} (hh : 0 < h) (hh1 : h < 1) :
    hRatio (fromH h) = h := by
  have ho := inverse_order hh hh1 (fromH_spec hh hh1).1
  exact le_antisymm (ho.1.mp le_rfl) (ho.2.mp le_rfl)

private theorem upper_inverse {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) :
    uMinus l ∈ Set.Ico 0 1 ∧ upper (uMinus l) = l := by
  rcases hl.eq_or_lt with hz | hp
  · subst l
    norm_num [uMinus, highH, fromH, zero_envelopes.2]
  obtain ⟨hh, hh1, hsq⟩ := highH_spec hp hl1
  obtain ⟨hu, hu1, _⟩ := fromH_spec hh hh1
  change 0 < uMinus l at hu
  change uMinus l < 1 at hu1
  have he := upper_invariant hu hu1
  rw [uMinus, ratio_at_inverse hh hh1, hsq] at he
  obtain ⟨ha, hb⟩ := upper_mem hu hu1
  refine ⟨⟨hu.le, hu1⟩, ?_⟩
  rcases lt_trichotomy (upper (uMinus l)) l with h | h | h
  · exact False.elim ((topShape_strictAnti ha.le h hl1).ne he.symm)
  · exact h
  · exact False.elim ((topShape_strictAnti hp.le h hb).ne he)

private theorem lower_inverse {l : ℝ} (hl : 0 ≤ l) (hh : l < 1/2) :
    uPlus l ∈ Set.Ico 0 1 ∧ lower (uPlus l) = l := by
  rcases hl.eq_or_lt with hz | hp
  · subst l
    norm_num [uPlus, lowH, fromH, zero_envelopes.1]
  obtain ⟨hq, hqh, hr⟩ := lowH_spec hp hh
  have hq1 := hqh.trans (highH_spec hp (by linarith)).2.1
  obtain ⟨hu, hu1, _⟩ := fromH_spec hq hq1
  change 0 < uPlus l at hu
  change uPlus l < 1 at hu1
  obtain ⟨ha, he⟩ := lower_root hu hu1
  have hratio : hRatio (uPlus l) = lowH l := ratio_at_inverse hq hq1
  rw [hratio] at he
  refine ⟨⟨hu.le, hu1⟩, ?_⟩
  rcases lt_trichotomy (lower (uPlus l)) l with h | h | h
  · linarith [residual_strictMono (h := lowH l) ha.le h]
  · exact h
  · linarith [residual_strictMono (h := lowH l) hp.le h]

/-- Corollary 1. Decisions for one fundamental line-voltage configuration. -/
theorem corollary1_compliance {V u : ℝ} (hV : 0 < V) (hV1 : V < 1)
    (hu : 0 ≤ u) (hu1 : u < 1) (φ : ℝ) :
    (lvur u φ ≤ lower V → u ≤ V) ∧ (upper V < lvur u φ → V < u) := by
  obtain ⟨ha, hb⟩ := physical_bounds hu hu1 φ
  exact ⟨fun h => (lower_increasing.le_iff_le ⟨hu, hu1⟩ ⟨hV.le, hV1⟩).1 (ha.trans h),
    fun h => (upper_increasing.lt_iff_lt ⟨hV.le, hV1⟩ ⟨hu, hu1⟩).1 (h.trans_le hb)⟩

/-- The minimum VUF realizes the compliant side; the other witness strictly exceeds V. -/
theorem corollary1_ambiguity {V L : ℝ} (hV : 0 < V) (hV1 : V < 1)
    (hD : lower V < L) (hU : L ≤ upper V) :
    (∃ φ, 0 < uMinus L ∧ uMinus L ≤ V ∧ (uMinus L < V ↔ L < upper V) ∧
      lvur (uMinus L) φ = L) ∧
    (∃ u φ : ℝ, V < u ∧ u < 1 ∧ lvur u φ = L) := by
  have hp := (lower_root hV hV1).1.trans hD
  have h1 := hU.trans_lt (upper_mem hV hV1).2
  obtain ⟨hm, he⟩ := upper_inverse hp.le h1
  have hmV := (upper_increasing.le_iff_le hm ⟨hV.le, hV1⟩).1 (he.trans_le hU)
  have hstrict : uMinus L < V ↔ L < upper V := by
    rw [← upper_increasing.lt_iff_lt hm ⟨hV.le, hV1⟩, he]
  have hh := highH_spec hp h1
  have hm0 : 0 < uMinus L := (fromH_spec hh.1 hh.2.1).1
  by_cases h : L < 1/2
  · obtain ⟨_, ⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := inverse_endpoints hp h
    obtain ⟨hq, heq⟩ := lower_inverse hp.le h
    exact ⟨⟨φ, hm0, hmV, hstrict, hφ⟩, ⟨uPlus L, ψ,
      (lower_increasing.lt_iff_lt ⟨hV.le, hV1⟩ hq).1 (hD.trans_eq heq.symm), hq.2, hψ⟩⟩
  · obtain ⟨⟨φ, hφ⟩, near⟩ := half_open_sharp (le_of_not_gt h) h1
    obtain ⟨u, ψ, hu, hu1, hψ⟩ := near (1-V) (sub_pos.mpr hV1)
    exact ⟨⟨φ, hm0, hmV, hstrict, hφ⟩, ⟨u, ψ, by linarith, hu1, hψ⟩⟩

/-- Compatibility means that the reading window intersects the forward LVUR interval. -/
private theorem reading_window {u L δ : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (hδ : 0 ≤ δ) :
    (∃ φ, |lvur u φ - L| ≤ δ) ↔ L-δ ≤ upper u ∧ lower u ≤ L+δ := by
  constructor
  · rintro ⟨φ, herr⟩
    obtain ⟨hl, hr⟩ := abs_le.mp herr
    obtain ⟨hD, hU⟩ := physical_bounds hu hu1 φ
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hU, hD⟩
    rcases hu.eq_or_lt with hz | hp
    · subst u
      rw [zero_envelopes.2] at hU
      rw [zero_envelopes.1] at hD
      exact ⟨0, by rw [(balance_iff le_rfl hu1 0).2 rfl]; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have henv := physical_bounds hp.le hu1 0
      obtain ⟨φ, he⟩ := (forward_interval hp hu1).2
        ⟨le_max_left (lower u) (L-δ), max_le (henv.1.trans henv.2) hU⟩
      refine ⟨φ, abs_le.mpr ⟨?_, ?_⟩⟩
      · linarith [le_max_right (lower u) (L-δ)]
      · linarith [max_le hD (show L-δ ≤ L+δ by linarith)]

/-- All VUF values compatible with an absolute reading error in the closed regime. -/
theorem rounded_readings {u L δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ L-δ) (hb : L+δ < 1/2) :
    (0 ≤ u ∧ u < 1 ∧ ∃ φ, |lvur u φ - L| ≤ δ) ↔
      uMinus (L-δ) ≤ u ∧ u ≤ uPlus (L+δ) := by
  obtain ⟨ham, hea⟩ := upper_inverse ha (by linarith)
  obtain ⟨hbm, heb⟩ := lower_inverse (by linarith) hb
  have compare (hu : u ∈ Set.Ico 0 1) := reading_window (L := L) hu.1 hu.2 hδ
  constructor
  · rintro ⟨hu, hu1, hw⟩
    obtain ⟨hU, hD⟩ := (compare ⟨hu, hu1⟩).1 hw
    exact ⟨(upper_increasing.le_iff_le ham ⟨hu, hu1⟩).1 (hea.trans_le hU),
      (lower_increasing.le_iff_le ⟨hu, hu1⟩ hbm).1 (hD.trans_eq heb.symm)⟩
  · rintro ⟨hl, hr⟩
    have hu : u ∈ Set.Ico 0 1 := ⟨ham.1.trans hl, hr.trans_lt hbm.2⟩
    exact ⟨hu.1, hu.2, (compare hu).2 ⟨hea.symm.trans_le (upper_increasing.monotoneOn ham hu hl),
      (lower_increasing.monotoneOn hu hbm hr).trans_eq heb⟩⟩

/-- Once the reading window reaches one half, the VUF supremum is the open cap one. -/
theorem rounded_readings_half_open {u L δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ L-δ)
    (ha1 : L-δ < 1) (hb : 1/2 ≤ L+δ) :
    (0 ≤ u ∧ u < 1 ∧ ∃ φ, |lvur u φ - L| ≤ δ) ↔ uMinus (L-δ) ≤ u ∧ u < 1 := by
  obtain ⟨ham, hea⟩ := upper_inverse ha ha1
  constructor
  · rintro ⟨hu, hu1, hw⟩
    have hU := ((reading_window hu hu1 hδ).1 hw).1
    exact ⟨(upper_increasing.le_iff_le ham ⟨hu, hu1⟩).1 (hea.trans_le hU), hu1⟩
  · rintro ⟨hl, hu1⟩
    have hu := ham.1.trans hl
    refine ⟨hu, hu1, (reading_window hu hu1 hδ).2
      ⟨hea.symm.trans_le (upper_increasing.monotoneOn ham ⟨hu, hu1⟩ hl), ?_⟩⟩
    rcases hu.eq_or_lt with hz | hp
    · subst u
      rw [zero_envelopes.1]
      linarith
    · exact (lower_lt_half hp hu1).le.trans hb

/-- The exact VUF cutoff that guarantees the NEMA five-percent LVUR ceiling. -/
theorem nema_five_percent {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    (∀ φ, lvur u φ ≤ 0.05) ↔ u ≤ uMinus 0.05 := by
  obtain ⟨hm, he⟩ := upper_inverse (l := 0.05) (by norm_num) (by norm_num)
  rw [← upper_increasing.le_iff_le ⟨hu, hu1⟩ hm, he]
  constructor
  · intro hall
    rcases hu.eq_or_lt with hz | hp
    · subst u
      norm_num [zero_envelopes.2]
    · have hat := (div_left_inj₀ hp.ne').mp (upper_attained hp hu1)
      exact hat ▸ hall (Real.pi/3)
  · exact fun h φ => (physical_bounds hu hu1 φ).2.trans h

/-- Entries are paired VUFs and angles for the same measurement intervals. -/
theorem compliance_95_percent {V : ℝ} (hV : 0 < V) (hV1 : V < 1)
    (readings : List (ℝ × ℝ)) (valid : ∀ p ∈ readings, p.1 ∈ Set.Ico 0 1)
    (passing : 95 * readings.length ≤
      100 * readings.countP (fun p => decide (lvur p.1 p.2 ≤ lower V))) :
    95 * readings.length ≤ 100 * readings.countP (fun p => decide (p.1 ≤ V)) := by
  apply passing.trans
  apply Nat.mul_le_mul_left
  apply List.countP_mono_left
  intro p hp h
  exact decide_eq_true ((corollary1_compliance hV hV1 (valid p hp).1 (valid p hp).2 p.2).1
    (of_decide_eq_true h))

private abbrev tripleMean (v : Fin 3 → ℝ) := mean3 (v 0) (v 1) (v 2)
private abbrev tripleLVUR (v : Fin 3 → ℝ) := lvur3 (v 0) (v 1) (v 2)

private theorem lvur_le_iff {v : Fin 3 → ℝ} (hv : 0 < tripleMean v) (t : ℝ) :
    tripleLVUR v ≤ t ↔ ∀ i, |v i / tripleMean v - 1| ≤ t := by
  have rel (i : Fin 3) : |v i / tripleMean v - 1| = |v i - tripleMean v| / tripleMean v := by
    calc
      _ = |(v i - tripleMean v) / tripleMean v| := by rw [sub_div, div_self hv.ne']
      _ = _ := by rw [abs_div, abs_of_pos hv]
  simp only [rel, tripleLVUR, lvur3, max_le_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

private theorem tripleLVUR_lt_two {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) :
    tripleLVUR v < 2 := by
  have hm : 0 < tripleMean v := div_pos (add_pos (add_pos (hv 0) (hv 1)) (hv 2)) (by norm_num)
  have hlt (i : Fin 3) : |v i / tripleMean v - 1| < 2 := by
    rw [abs_lt]
    have hvi : 0 < v i := hv i
    have hsum : v i < 3 * tripleMean v := by
      unfold tripleMean mean3
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [hv 0, hv 1, hv 2]
    constructor
    · have : 0 < v i / tripleMean v := div_pos hvi hm
      linarith
    · exact sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hm).mpr (by linarith))
  have hrel (i : Fin 3) : |v i - tripleMean v| / tripleMean v = |v i / tripleMean v - 1| := by
    symm
    calc
      |v i / tripleMean v - 1| = |(v i - tripleMean v) / tripleMean v| := by rw [sub_div, div_self hm.ne']
      _ = |v i - tripleMean v| / tripleMean v := by rw [abs_div, abs_of_pos hm]
  unfold tripleLVUR lvur3
  dsimp only
  change max (max (|v 0 - tripleMean v| / tripleMean v) (|v 1 - tripleMean v| / tripleMean v))
    (|v 2 - tripleMean v| / tripleMean v) < 2
  simp only [hrel, max_lt_iff]
  exact ⟨⟨hlt 0, hlt 1⟩, hlt 2⟩

private theorem lvur3_scale_pos {t x y z : ℝ} (ht : 0 < t) :
    lvur3 (t * x) (t * y) (t * z) = lvur3 x y z := by
  have hmean : mean3 (t * x) (t * y) (t * z) = t * mean3 x y z := by unfold mean3; ring
  have hterm (u : ℝ) : |t * u - t * mean3 x y z| / (t * mean3 x y z) = |u - mean3 x y z| / mean3 x y z := by
    rw [← mul_sub, abs_mul, abs_of_pos ht, mul_div_mul_left _ _ ht.ne']
  unfold lvur3
  dsimp only
  rw [hmean, hterm x, hterm y, hterm z]

/-- Exact mean-coupled fractional-linear upper transfer when `v_i ≤ w_i ≤ c * v_i`. -/
private theorem transfer_sharp {v w : Fin 3 → ℝ} {c : ℝ} (hc : 1 ≤ c)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i) (hvw : ∀ i, v i ≤ w i ∧ w i ≤ c * v i) :
    tripleLVUR v ≤ (2 * (c - 1) + (2 * c + 1) * tripleLVUR w) / (c + 2 + (c - 1) * tripleLVUR w) := by
  have hc0 : 0 < c := by linarith
  have hmv : 0 < tripleMean v := div_pos (add_pos (add_pos (hv 0) (hv 1)) (hv 2)) (by norm_num)
  have hmw : 0 < tripleMean w := div_pos (add_pos (add_pos (hw 0) (hw 1)) (hw 2)) (by norm_num)
  let R := tripleLVUR w
  have hR0 : 0 ≤ R := (abs_nonneg _).trans ((lvur_le_iff (v := w) hmw R).1 le_rfl 0)
  have hden1 : 0 < c + 2 + (c - 1) * R := by nlinarith
  have hden2 : 0 < 2 * c + 1 + (c - 1) * R := by nlinarith
  apply (lvur_le_iff (v := v) hmv _).2
  intro i
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((lvur_le_iff (v := w) hmw R).1 le_rfl i)
  have hwi_lo : (1 - R) * tripleMean w ≤ w i := by
    have := (le_div_iff₀ hmw).mp (show 1 - R ≤ w i / tripleMean w by linarith)
    linarith
  have hwi_hi : w i ≤ (1 + R) * tripleMean w := by
    have := (div_le_iff₀ hmw).mp (show w i / tripleMean w ≤ 1 + R by linarith)
    linarith
  have hrest_lo : (3 * tripleMean w - w i) ≤ c * (3 * tripleMean v - v i) := by
    unfold tripleMean mean3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [(hvw 0).2, (hvw 1).2, (hvw 2).2]
  have hrest_hi : 3 * tripleMean v - v i ≤ 3 * tripleMean w - w i := by
    unfold tripleMean mean3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [(hvw 0).1, (hvw 1).1, (hvw 2).1]
  have hvi_hi : v i ≤ w i := (hvw i).1
  have hvi_lo : w i ≤ c * v i := (hvw i).2
  have hrest_w_pos : 0 < 3 * tripleMean w - w i := by
    unfold tripleMean mean3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [hw 0, hw 1, hw 2]
  have hrest_v_pos : 0 < 3 * tripleMean v - v i := by
    unfold tripleMean mean3
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [hv 0, hv 1, hv 2]
  apply abs_le.mpr
  constructor
  · have hlow_step : 1 - v i / tripleMean v ≤ (2 * (c - 1) + (c + 2) * R) / (2 * c + 1 + (c - 1) * R) := by
      have h1 : (3 * c - (c - 1) * (1 - R)) * v i ≥ 3 * (1 - R) * tripleMean v := by
        have hcross : w i * (3 * tripleMean v - v i) ≤ c * v i * (3 * tripleMean w - w i) :=
          mul_le_mul hvi_lo hrest_hi hrest_v_pos.le (mul_nonneg hc0.le (hv i).le)
        have hcross2 : 3 * w i * tripleMean v ≤ v i * (3 * c * tripleMean w - (c - 1) * w i) := by
          linarith
        by_cases h1R : 1 - R ≤ 0
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg h1R hmv.le,
            mul_nonneg (show 0 ≤ 3 * c - (c - 1) * (1 - R) by nlinarith) (hv i).le]
        · have h1R : 0 < 1 - R := lt_of_not_ge h1R
          have hmon : 3 * ((1 - R) * tripleMean w) * tripleMean v + (c - 1) * v i * ((1 - R) * tripleMean w) ≤
              3 * w i * tripleMean v + (c - 1) * v i * w i := by
            have hfac : 0 ≤ 3 * tripleMean v + (c - 1) * v i := by nlinarith [hv i]
            nlinarith [mul_le_mul_of_nonneg_left hwi_lo hfac]
          have hcomb : (3 * (1 - R) * tripleMean v + (c - 1) * (1 - R) * v i) * tripleMean w ≤
              3 * c * v i * tripleMean w := by linarith
          nlinarith [hmw]
      have hdiv : 3 * (1 - R) / (2 * c + 1 + (c - 1) * R) ≤ v i / tripleMean v := by
        rw [div_le_div_iff₀ hden2 hmv]
        linarith
      have hid : 1 - 3 * (1 - R) / (2 * c + 1 + (c - 1) * R) =
          (2 * (c - 1) + (c + 2) * R) / (2 * c + 1 + (c - 1) * R) := by
        field_simp; ring
      linarith
    have hcomp : (2 * (c - 1) + (c + 2) * R) / (2 * c + 1 + (c - 1) * R) ≤
        (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
      rw [div_le_div_iff₀ hden2 hden1]
      nlinarith [sq_nonneg (c - 1), sq_nonneg R]
    linarith
  · have hcross : v i * (3 * tripleMean w - w i) ≤ c * w i * (3 * tripleMean v - v i) := by
      have hm := mul_le_mul hvi_hi hrest_lo hrest_w_pos.le (hw i).le
      linarith
    have hcross2 : v i * (3 * tripleMean w + (c - 1) * w i) ≤ 3 * c * w i * tripleMean v := by
      linarith
    have hmon : (3 * c * tripleMean v - (c - 1) * v i) * w i ≤
        (3 * c * tripleMean v - (c - 1) * v i) * ((1 + R) * tripleMean w) := by
      have hcoeff : 0 ≤ 3 * c * tripleMean v - (c - 1) * v i := by
        have hvlt : v i < 3 * tripleMean v := by
          unfold tripleMean mean3
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [hv 0, hv 1, hv 2]
        nlinarith [hv i]
      exact mul_le_mul_of_nonneg_left hwi_hi hcoeff
    have hcomb : v i * (3 + (c - 1) * (1 + R)) * tripleMean w ≤
        3 * c * (1 + R) * tripleMean v * tripleMean w := by linarith
    have hfin : v i * (c + 2 + (c - 1) * R) ≤ 3 * c * (1 + R) * tripleMean v := by
      nlinarith [hmw]
    have hdiv : v i / tripleMean v ≤ 3 * c * (1 + R) / (c + 2 + (c - 1) * R) := by
      rw [div_le_div_iff₀ hmv hden1]
      linarith
    have hid : 3 * c * (1 + R) / (c + 2 + (c - 1) * R) - 1 =
        (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
      field_simp; ring
    linarith

/-- Corollary 2 (generalized sharp mean-coupled bound). Covers harmonic distortion
    (`a = 1, b = √(1 + τ²)`) and per-channel gain/calibration mismatch (`a = 1 - ε, b = 1 + ε`),
    or both combined, with `c = b / a`. -/
theorem corollary2_rms (m s : Fin 3 → ℝ) {a b : ℝ}
    (hm : ∀ i, 0 < m i) (ha : 0 < a) (hs : ∀ i, a ≤ s i ∧ s i ≤ b) :
    let c := b / a
    let r := fun i => m i * s i
    let F := lvur3 (m 0) (m 1) (m 2)
    let R := lvur3 (r 0) (r 1) (r 2)
    max 0 (((c + 2) * R - 2 * (c - 1)) / ((2 * c + 1) - (c - 1) * R)) ≤ F ∧
      F ≤ (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
  let c := b / a
  let r (i : Fin 3) := m i * s i
  let w (i : Fin 3) := r i / a
  let v (i : Fin 3) := c * m i
  have hc : 1 ≤ c := (one_le_div ha).mpr ((hs 0).1.trans (hs 0).2)
  have hc0 : 0 < c := by linarith
  have hw (i : Fin 3) : 0 < w i := div_pos (mul_pos (hm i) (ha.trans_le (hs i).1)) ha
  have hv (i : Fin 3) : 0 < v i := mul_pos hc0 (hm i)
  have hmw (i : Fin 3) : m i ≤ w i ∧ w i ≤ c * m i := by
    dsimp [w, r, c]
    constructor
    · rw [le_div_iff₀ ha]; nlinarith [(hs i).1, hm i]
    · rw [div_le_iff₀ ha]; field_simp [ha.ne']; nlinarith [(hs i).2, hm i]
  have hwm (i : Fin 3) : w i ≤ v i ∧ v i ≤ c * w i := by
    dsimp [v]
    exact ⟨(hmw i).2, mul_le_mul_of_nonneg_left (hmw i).1 hc0.le⟩
  have hRw : tripleLVUR w = tripleLVUR r := by
    unfold tripleLVUR
    dsimp only [w]
    rw [show r 0 / a = a⁻¹ * r 0 by ring, show r 1 / a = a⁻¹ * r 1 by ring,
      show r 2 / a = a⁻¹ * r 2 by ring]
    exact lvur3_scale_pos (inv_pos.mpr ha)
  have hFv : tripleLVUR v = tripleLVUR m := lvur3_scale_pos hc0
  have hup := transfer_sharp hc hm hw hmw
  rw [hRw] at hup
  have hrev := transfer_sharp hc hw hv hwm
  rw [hRw, hFv] at hrev
  have hhm : 0 < tripleMean m := div_pos (add_pos (add_pos (hm 0) (hm 1)) (hm 2)) (by norm_num)
  have hF0 : 0 ≤ tripleLVUR m := (abs_nonneg _).trans ((lvur_le_iff (v := m) hhm _).1 le_rfl 0)
  have hRlt2 : tripleLVUR r < 2 := by
    rw [← hRw]; exact tripleLVUR_lt_two hw
  have hden_lo : 0 < (2 * c + 1) - (c - 1) * tripleLVUR r := by nlinarith
  have hden_rev : 0 < c + 2 + (c - 1) * tripleLVUR m := by nlinarith
  change max 0 (((c + 2) * tripleLVUR r - 2 * (c - 1)) / ((2 * c + 1) - (c - 1) * tripleLVUR r)) ≤ tripleLVUR m ∧
    tripleLVUR m ≤ (2 * (c - 1) + (2 * c + 1) * tripleLVUR r) / (c + 2 + (c - 1) * tripleLVUR r)
  refine ⟨max_le hF0 ?_, hup⟩
  rw [div_le_iff₀ hden_lo]
  have hmul := (le_div_iff₀ hden_rev).mp hrev
  linarith

/-- Sharpness of the upper endpoint of Corollary 2: attained by the physically closed
    harmonic configuration `r = (1+R, 1-R/2, 1-R/2)` with `s = (1, c, c)` (zero residual on
    line 0 and opposite equal residuals on lines 1 and 2). -/
theorem corollary2_rms_upper_attained {R c : ℝ} (hR : 0 ≤ R) (hR1 : R < 1) (hc : 1 ≤ c) :
    let m : Fin 3 → ℝ := ![1 + R, (1 - R / 2) / c, (1 - R / 2) / c]
    let s : Fin 3 → ℝ := ![1, c, c]
    (∀ i, 0 < m i) ∧ (∀ i, 1 ≤ s i ∧ s i ≤ c) ∧
      lvur3 (m 0 * s 0) (m 1 * s 1) (m 2 * s 2) = R ∧
      lvur3 (m 0) (m 1) (m 2) = (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) ∧
      ((2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) < 1 / 2 ↔
        m 0 < m 1 + m 2 ∧ m 1 < m 0 + m 2 ∧ m 2 < m 0 + m 1) := by
  have hc0 : 0 < c := by linarith
  have hden : 0 < c + 2 + (c - 1) * R := by nlinarith
  let m : Fin 3 → ℝ := ![1 + R, (1 - R / 2) / c, (1 - R / 2) / c]
  let s : Fin 3 → ℝ := ![1, c, c]
  have hm_pos : ∀ i, 0 < m i := by
    intro i
    fin_cases i <;> dsimp [m]
    · linarith
    · exact div_pos (by linarith) hc0
    · exact div_pos (by linarith) hc0
  have hs_ok : ∀ i, 1 ≤ s i ∧ s i ≤ c := by
    intro i
    fin_cases i <;> dsimp [s]
    · exact ⟨le_rfl, hc⟩
    · exact ⟨hc, le_rfl⟩
    · exact ⟨hc, le_rfl⟩
  have hr0 : m 0 * s 0 = 1 + R := by dsimp [m, s]; ring
  have hr1 : m 1 * s 1 = 1 - R / 2 := by dsimp [m, s]; field_simp [hc0.ne']
  have hr2 : m 2 * s 2 = 1 - R / 2 := by dsimp [m, s]; field_simp [hc0.ne']
  have hR_eq : lvur3 (m 0 * s 0) (m 1 * s 1) (m 2 * s 2) = R := by
    rw [hr0, hr1, hr2]
    unfold lvur3 mean3
    dsimp only
    have hmean : (1 + R + (1 - R / 2) + (1 - R / 2)) / 3 = 1 := by ring
    rw [hmean]
    simp only [div_one, show 1 + R - 1 = R by ring, show 1 - R / 2 - 1 = -(R / 2) by ring,
      abs_neg, abs_of_nonneg hR, abs_of_nonneg (show 0 ≤ R / 2 by linarith)]
    rw [max_eq_left (by linarith : R / 2 ≤ R), max_eq_left (by linarith : R / 2 ≤ R)]
  have hM_eq : lvur3 (m 0) (m 1) (m 2) = (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
    dsimp [m]
    unfold lvur3 mean3
    dsimp only
    have hmean : (1 + R + (1 - R / 2) / c + (1 - R / 2) / c) / 3 = (c + 2 + (c - 1) * R) / (3 * c) := by
      field_simp [hc0.ne']; ring
    rw [hmean]
    have hd0 : 1 + R - (c + 2 + (c - 1) * R) / (3 * c) = (2 * (c - 1) + (2 * c + 1) * R) / (3 * c) := by
      field_simp [hc0.ne']; ring
    have hd1 : (1 - R / 2) / c - (c + 2 + (c - 1) * R) / (3 * c) = -(2 * (c - 1) + (2 * c + 1) * R) / (6 * c) := by
      field_simp [hc0.ne']; ring
    have hnum_nn : 0 ≤ 2 * (c - 1) + (2 * c + 1) * R := by nlinarith
    rw [hd0, hd1, abs_of_nonneg (by positivity),
      show -(2 * (c - 1) + (2 * c + 1) * R) / (6 * c) = -((2 * (c - 1) + (2 * c + 1) * R) / (6 * c)) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    have hq0 : (2 * (c - 1) + (2 * c + 1) * R) / (3 * c) / ((c + 2 + (c - 1) * R) / (3 * c)) =
        (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
      field_simp [hc0.ne', hden.ne']
    have hq1 : (2 * (c - 1) + (2 * c + 1) * R) / (6 * c) / ((c + 2 + (c - 1) * R) / (3 * c)) =
        (2 * (c - 1) + (2 * c + 1) * R) / (2 * (c + 2 + (c - 1) * R)) := by
      field_simp [hc0.ne', hden.ne']; ring
    rw [hq0, hq1]
    have hhalf : (2 * (c - 1) + (2 * c + 1) * R) / (2 * (c + 2 + (c - 1) * R)) ≤
        (2 * (c - 1) + (2 * c + 1) * R) / (c + 2 + (c - 1) * R) := by
      apply div_le_div_of_nonneg_left hnum_nn hden (by linarith)
    rw [max_eq_left hhalf, max_eq_left hhalf]
  refine ⟨hm_pos, hs_ok, hR_eq, hM_eq, ?_⟩
  dsimp [m]
  have h12 : (1 - R / 2) / c < 1 + R + (1 - R / 2) / c := by linarith
  constructor
  · intro hlt
    have hlin := (div_lt_iff₀ hden).mp hlt
    refine ⟨?_, h12, h12⟩
    have hsum : (1 - R / 2) / c + (1 - R / 2) / c = (2 - R) / c := by ring
    rw [hsum, lt_div_iff₀ hc0]
    linarith
  · rintro ⟨h0, _, _⟩
    have hsum : (1 - R / 2) / c + (1 - R / 2) / c = (2 - R) / c := by ring
    rw [hsum, lt_div_iff₀ hc0] at h0
    rw [div_lt_iff₀ hden]
    linarith

/-- Windowwise quadratic-mean pooling certificate: pooling the squared pointwise upper bounds
    upper-bounds the quadratic-mean VUF across any list of fundamental windows with `L_j < 1/2`. -/
theorem pooling_rms_certificate (readings : List (ℝ × ℝ))
    (valid : ∀ p ∈ readings, 0 ≤ p.1 ∧ p.1 < 1 ∧ lvur p.1 p.2 < 1 / 2) :
    (readings.map (fun p => p.1 ^ 2)).sum ≤
      (readings.map (fun p => (uPlus (lvur p.1 p.2)) ^ 2)).sum := by
  induction readings with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp := valid p List.mem_cons_self
    have hps := ih (fun q hq => valid q (List.mem_cons_of_mem p hq))
    have hpoint : p.1 ≤ uPlus (lvur p.1 p.2) := by
      rcases hp.1.eq_or_lt with hz | hpos
      · rw [← hz, (balance_iff le_rfl (by norm_num : (0 : ℝ) < 1) p.2).2 rfl]
        norm_num [uPlus, lowH, fromH]
      · have hl_pos : 0 < lvur p.1 p.2 :=
          (lower_root hpos hp.2.1).1.trans_le ((forward_interval hpos hp.2.1).mp ⟨p.2, rfl⟩).1
        exact ((inverse_closed hl_pos hp.2.2 p.1).mp ⟨hpos, hp.2.1, p.2, rfl⟩).2
    have hsq : p.1 ^ 2 ≤ (uPlus (lvur p.1 p.2)) ^ 2 :=
      sq_le_sq₀ hp.1 (hp.1.trans hpoint) |>.mpr hpoint
    linarith

/-- Secant/chord pooling certificate: if every window has `LVUR ≤ Lmax < 1/2`, then the
    quadratic-mean VUF is bounded by `(u_+(Lmax)/Lmax) * L_agg`, needing only `L_agg` and `Lmax`. -/
theorem pooling_chord_certificate {Lmax : ℝ} (hLhalf : Lmax < 1 / 2)
    (readings : List (ℝ × ℝ))
    (valid : ∀ p ∈ readings, 0 ≤ p.1 ∧ p.1 < 1 ∧ lvur p.1 p.2 ≤ Lmax) :
    (readings.map (fun p => p.1 ^ 2)).sum ≤
      (uPlus Lmax / Lmax) ^ 2 * (readings.map (fun p => (lvur p.1 p.2) ^ 2)).sum := by
  induction readings with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hp := valid p List.mem_cons_self
    have hps := ih (fun q hq => valid q (List.mem_cons_of_mem p hq))
    have hpoint : p.1 ≤ (uPlus Lmax / Lmax) * lvur p.1 p.2 := by
      rcases hp.1.eq_or_lt with hz | hpos
      · rw [← hz, (balance_iff le_rfl (by norm_num : (0 : ℝ) < 1) p.2).2 rfl]; simp
      · have hl_pos : 0 < lvur p.1 p.2 :=
          (lower_root hpos hp.2.1).1.trans_le ((forward_interval hpos hp.2.1).mp ⟨p.2, rfl⟩).1
        have hup := ((inverse_closed hl_pos (hp.2.2.trans_lt hLhalf) p.1).mp ⟨hpos, hp.2.1, p.2, rfl⟩).2
        have hratio : uPlus (lvur p.1 p.2) / lvur p.1 p.2 ≤ uPlus Lmax / Lmax := by
          rcases hp.2.2.eq_or_lt with heq | hlt
          · rw [heq]
          · exact (uPlus_over_L_strictMono hl_pos hlt hLhalf).le
        have hmul := (div_le_iff₀ hl_pos).mp hratio
        linarith
    have hsq : p.1 ^ 2 ≤ (uPlus Lmax / Lmax) ^ 2 * (lvur p.1 p.2) ^ 2 := by
      rw [← mul_pow]
      exact (sq_le_sq₀ hp.1 (hp.1.trans hpoint)).mpr hpoint
    linarith

/-- Counterexample proving that substituting a 10-minute quadratic-mean LVUR directly into `D(V)`
    is unsafe: two equal-weight windows (`0%` and `2.4488%`) satisfy `L_agg ≤ D(2%)` yet `u_agg > 2%`. -/
theorem pooling_direct_D_counterexample :
    ∃ (u₁ φ₁ u₂ φ₂ : ℝ),
      0 ≤ u₁ ∧ u₁ < 1 ∧ 0 ≤ u₂ ∧ u₂ < 1 ∧
      (lvur u₁ φ₁) ^ 2 + (lvur u₂ φ₂) ^ 2 ≤ 2 * (lower 0.02) ^ 2 ∧
      2 * (0.02 : ℝ) ^ 2 < u₁ ^ 2 + u₂ ^ 2 := by
  let L₂ : ℝ := 0.024488
  have hL₂_pos : 0 < L₂ := by dsimp [L₂]; norm_num
  have hL₂_half : L₂ < 1 / 2 := by dsimp [L₂]; norm_num
  have hL₂_lt1 : L₂ < 1 := by dsimp [L₂]; norm_num
  obtain ⟨hord, _, φ₂, hφ₂⟩ := inverse_endpoints hL₂_pos hL₂_half
  obtain ⟨hu₂, hu₂1, _⟩ := (inverse_closed hL₂_pos hL₂_half (uPlus L₂)).mpr ⟨hord.le, le_rfl⟩
  refine ⟨0, 0, uPlus L₂, φ₂, le_rfl, by norm_num, hu₂.le, hu₂1, ?_, ?_⟩
  · have hlv0 : lvur 0 0 = 0 := (balance_iff le_rfl (by norm_num) 0).2 rfl
    rw [hlv0, hφ₂]
    have hD_pos : 0 < lower 0.02 := (lower_root (by norm_num) (by norm_num)).1
    have hD_root : residual (hRatio 0.02) (lower 0.02) = 0 := (lower_root (by norm_num) (by norm_num)).2
    let x := L₂ / Real.sqrt 2
    have hx_pos : 0 < x := div_pos hL₂_pos (Real.sqrt_pos.mpr (by norm_num))
    have hx_sq : x ^ 2 = L₂ ^ 2 / 2 := by
      dsimp [x]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hres_neg : residual (hRatio 0.02) x < 0 := by
      unfold residual hRatio
      rw [hx_sq]
      dsimp [L₂]
      norm_num
    have hx_lt_D : x < lower 0.02 := by
      by_contra! hge
      have hge0 : 0 ≤ residual (hRatio 0.02) x := by
        rcases hge.eq_or_lt with heq | hgt
        · rw [← heq, hD_root]
        · linarith [residual_strictMono (h := hRatio 0.02) hD_pos.le hgt]
      linarith
    have hsq := (sq_lt_sq₀ hx_pos.le hD_pos.le).mpr hx_lt_D
    rw [hx_sq] at hsq
    linarith
  · obtain ⟨hlo_pos, hlo_hi, _⟩ := lowH_spec hL₂_pos hL₂_half
    have hlo_lt : lowH L₂ < 9992 / 10008 := by
      have hsq : (lowH L₂) ^ 2 < (9992 / 10008 : ℝ) ^ 2 := by
        unfold lowH
        rw [div_pow, Real.sq_sqrt (by dsimp [L₂]; norm_num)]
        dsimp [L₂]; norm_num
      nlinarith
    have hu_sq : (uPlus L₂) ^ 2 = (1 - lowH L₂) / (1 + lowH L₂) :=
      (fromH_spec hlo_pos (hlo_hi.trans (highH_spec hL₂_pos hL₂_lt1).2.1)).2.2
    have hden : 0 < 1 + lowH L₂ := by linarith
    have hgt : (0.0008 : ℝ) < (1 - lowH L₂) / (1 + lowH L₂) := by
      rw [lt_div_iff₀ hden]; linarith
    rw [← hu_sq] at hgt
    norm_num at hgt ⊢
    linarith

end VUFBounds
