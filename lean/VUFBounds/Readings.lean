import VUFBounds.Phasors
noncomputable section
namespace VUFBounds

/-- Decimal bounds in percent; each comparison reduces to rational arithmetic. -/
private theorem enclose {l a b c d : ℝ} (hl : 0 < l) (hl' : l < 1/2)
    (ha : a/100 ∈ Set.Ioo (0:ℝ) 1) (hb : b/100 ∈ Set.Ioo (0:ℝ) 1)
    (hc : c/100 ∈ Set.Ioo (0:ℝ) 1) (hd : d/100 ∈ Set.Ioo (0:ℝ) 1)
    (ea : topShape l ≤ (hRatio (a/100))^2) (eb : (hRatio (b/100))^2 ≤ topShape l)
    (ec : 1-4*l^2 ≤ (hRatio (c/100))^2*(1+2*l^2/3)^2)
    (ed : (hRatio (d/100))^2*(1+2*l^2/3)^2 ≤ 1-4*l^2) :
    a ≤ 100*uMinus l ∧ 100*uMinus l ≤ b ∧ c ≤ 100*uPlus l ∧ 100*uPlus l ≤ d := by
  obtain ⟨hh,hh₁,hs⟩ := highH_spec hl (by linarith)
  obtain ⟨hq,hqh,hr⟩ := lowH_spec hl hl'
  have hd' : 0 < (1+2*l^2/3)^2 := by positivity
  unfold residual at hr
  have e₁ := (inverse_order hh hh₁ ha.1).2.mpr
    ((sq_le_sq₀ hh.le (hRatio_mem ha.1 ha.2).1.le).mp (hs ▸ ea))
  have e₂ := (inverse_order hh hh₁ hb.1).1.mpr
    ((sq_le_sq₀ (hRatio_mem hb.1 hb.2).1.le hh.le).mp (hs ▸ eb))
  have e₃ := (inverse_order hq (hqh.trans hh₁) hc.1).2.mpr
    ((sq_le_sq₀ hq.le (hRatio_mem hc.1 hc.2).1.le).mp ((mul_le_mul_iff_left₀ hd').mp (by linarith only [ec,hr])))
  have e₄ := (inverse_order hq (hqh.trans hh₁) hd.1).1.mpr
    ((sq_le_sq₀ (hRatio_mem hd.1 hd.2).1.le hq.le).mp ((mul_le_mul_iff_left₀ hd').mp (by linarith only [ed,hr])))
  unfold uMinus uPlus
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem two_percent_reading :
    1.99039029 ≤ 100*uMinus 0.02 ∧ 100*uMinus 0.02 ≤ 1.99039030 ∧
      2.31005595 ≤ 100*uPlus 0.02 ∧ 100*uPlus 0.02 ≤ 2.31005596 := by
  apply enclose <;> norm_num [Set.mem_Ioo,topShape,hRatio]

theorem five_percent_reading :
    4.94338657 ≤ 100*uMinus 0.05 ∧ 100*uMinus 0.05 ≤ 4.94338658 ∧
      5.78378003 ≤ 100*uPlus 0.05 ∧ 100*uPlus 0.05 ≤ 5.78378004 := by
  apply enclose <;> norm_num [Set.mem_Ioo,topShape,hRatio]

theorem ten_percent_reading :
    9.79456230 ≤ 100*uMinus 0.10 ∧ 100*uMinus 0.10 ≤ 9.79456231 ∧
      11.63053947 ≤ 100*uPlus 0.10 ∧ 100*uPlus 0.10 ≤ 11.63053948 := by
  apply enclose <;> norm_num [Set.mem_Ioo,topShape,hRatio]

theorem twenty_percent_reading :
    19.32295650 ≤ 100*uMinus 0.20 ∧ 100*uMinus 0.20 ≤ 19.32295651 ∧
      23.80885689 ≤ 100*uPlus 0.20 ∧ 100*uPlus 0.20 ≤ 23.80885690 := by
  apply enclose <;> norm_num [Set.mem_Ioo,topShape,hRatio]

private theorem enclose_threshold {v d u : ℝ} (hv : 0 < v) (hv1 : v < 1)
    (hu : 0 < u)
    (ed : (hRatio v)^2 * (1 + 2 * d^2 / 3)^2 ≤ 1 - 4 * d^2)
    (eu : topShape u ≤ (hRatio v)^2) :
    d ≤ lower v ∧ upper v ≤ u := by
  constructor
  · have hD := lower_root hv hv1
    by_contra! hlt
    have hpos : 0 < residual (hRatio v) d := by
      linarith [residual_strictMono (h := hRatio v) hD.1.le hlt, hD.2]
    unfold residual at hpos
    linarith
  · have hU := upper_mem hv hv1
    have hinv := upper_invariant hv hv1
    by_contra! hlt
    have hanti := topShape_strictAnti hu.le hlt hU.2
    linarith

/-- Machine-checked verification of all 12 outward-rounded compliance and violation thresholds
    in Table 1 (IEC 60034-1, EN 50160, IEC 61000-2-2, and GB/T 15543). -/
theorem table1_thresholds :
    (0.008659 ≤ lower 0.01  ∧ upper 0.01  ≤ 0.010025) ∧
    (0.011257 ≤ lower 0.013 ∧ upper 0.013 ≤ 0.013042) ∧
    (0.012988 ≤ lower 0.015 ∧ upper 0.015 ≤ 0.015055) ∧
    (0.017316 ≤ lower 0.02  ∧ upper 0.02  ≤ 0.020098) ∧
    (0.022508 ≤ lower 0.026 ∧ upper 0.026 ≤ 0.026163) ∧
    (0.034611 ≤ lower 0.04  ∧ upper 0.04  ≤ 0.040377) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply enclose_threshold <;> norm_num [topShape, hRatio]
end VUFBounds

namespace VUFBounds
open Real

theorem two_percent_counterexample :
    ∃ q : ℂ, lineA q+lineB q+lineC q=0 ∧ lineLVUR q=0.02 ∧ ‖q‖=uPlus 0.02 ∧
      (2/sqrt 3)*lineLVUR q < ‖q‖ := by
  have hl : (0:ℝ)<0.02 := by norm_num
  have hh : (0.02:ℝ)<1/2 := by norm_num
  obtain ⟨he,_,φ,hφ⟩ := inverse_endpoints hl hh
  obtain ⟨hu,hu1,_⟩ := (inverse_closed hl hh _).mpr ⟨he.le,le_rfl⟩
  have hs := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hs' : (1.73205:ℝ) < sqrt 3 := by nlinarith [sqrt_nonneg (3:ℝ)]
  have hb := two_percent_reading.2.2.1
  refine ⟨negSeq (uPlus 0.02) φ,zero_sequence_free _,(lineLVUR_eq hu hu1 φ).trans hφ,
    negSeq_norm hu.le _,?_⟩
  rw [lineLVUR_eq hu hu1,hφ,negSeq_norm hu.le,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left hs' hu]
end VUFBounds
