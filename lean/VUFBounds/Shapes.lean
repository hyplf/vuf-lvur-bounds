import VUFBounds
noncomputable section
namespace VUFBounds

def residual (h l : ℝ) := h^2*(1+2*l^2/3)^2 + 4*l^2 - 1

theorem residual_strictMono {h x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    residual h x < residual h y := by
  have hs : x^2 < y^2 := by nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y+x by linarith)]
  have h₁ : (1+2*x^2/3)^2 ≤ (1+2*y^2/3)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  unfold residual
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg h)]

/-- The algebraic slack vanishes exactly at the AP endpoint. -/
theorem reduced_residual {h d w : ℝ} (hd : 0 < 1-2*d) (hw : w^2 ≤ d^2)
    (he : reducedShape d w = h^2) :
    0 ≤ residual h |d| ∧ (residual h |d| = 0 ↔ w^2 = d^2) := by
  have hd₀ : 0 < 1+d^2/2+w^2/6 := by positivity
  have hval := (div_eq_iff (sq_pos_of_pos hd₀).ne').mp he
  have hdif : (1+d^2/2+w^2/6)^2 ≤ (1+2*d^2/3)^2 :=
    pow_le_pow_left₀ hd₀.le (by linarith) 2
  have hslack : (1-2*d)*(d^2-w^2) ≤ residual h |d| := by
    unfold residual
    rw [sq_abs]
    nlinarith only [hval, mul_le_mul_of_nonneg_left hdif (sq_nonneg h)]
  refine ⟨(mul_nonneg hd.le (sub_nonneg.mpr hw)).trans hslack, ?_⟩
  constructor
  · intro hz
    by_contra! hn
    have := mul_pos hd (sub_pos.mpr (lt_of_le_of_ne hw hn))
    linarith
  · intro hh
    unfold residual
    rw [sq_abs]
    rw [hh] at hval
    linear_combination -hval

theorem ordered_shape_data {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hs : 0 < shape a b c) :
    ∃ d w : ℝ, |d| = lvur3 a b c ∧ 0 ≤ w ∧ w ≤ |d| ∧ 0 < 1-2*d ∧
      shape a b c = reducedShape d w ∧
      (w = |d| ↔ 2*b = a+c) ∧ (d < 0 ∧ w = 0 → a=b) := by
  let m := mean3 a b c
  have hsum : 3*m = a+b+c := by unfold m mean3; ring
  have hm : 0 < m := by linarith
  have ham : 0 ≤ a-m := by linarith
  have hcm : c-m ≤ 0 := by linarith
  have htri : a < b+c := by
    by_contra! hn
    have hh : 3*(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) (by linarith)) (by linarith)
    exact hs.not_ge (div_nonpos_of_nonpos_of_nonneg hh (sq_nonneg _))
  change ∃ d w : ℝ, |d| = max (max (|a-m|/m) (|b-m|/m)) (|c-m|/m) ∧ _
  rw [abs_of_nonneg ham, abs_of_nonpos hcm]
  by_cases hb : b ≤ m
  · refine ⟨(a-m)/m,(b-c)/m,?_⟩
    rw [abs_of_nonneg (div_nonneg ham hm.le), abs_of_nonpos (sub_nonpos.mpr hb)]
    refine ⟨?_, div_nonneg (sub_nonneg.mpr hcb) hm.le,
      (div_le_div_iff_of_pos_right hm).mpr (by linarith), ?_, normalized_invariant hm.ne', ?_, ?_⟩
    · rw [max_eq_left ((div_le_div_iff_of_pos_right hm).mpr (by linarith)),
        max_eq_left ((div_le_div_iff_of_pos_right hm).mpr (by linarith))]
    · have hh : (a-m)/m < 1/2 := (div_lt_iff₀ hm).mpr (by linarith)
      linarith
    · rw [div_left_inj₀ hm.ne']
      constructor <;> intro hh <;> linarith
    · intro hh
      exact False.elim ((div_nonneg ham hm.le).not_gt hh.1)
  · refine ⟨(c-m)/m,(a-b)/m,?_⟩
    have hce : |(c-m)/m| = -(c-m)/m := by rw [abs_div, abs_of_nonpos hcm, abs_of_pos hm]
    rw [hce, abs_of_nonneg (by linarith : 0 ≤ b-m)]
    have hperm : shape a b c = shape c a b := by unfold shape; ring
    have hm' : mean3 c a b = m := by unfold m mean3; ring
    refine ⟨?_,div_nonneg (sub_nonneg.mpr hba) hm.le,
      (div_le_div_iff_of_pos_right hm).mpr (by linarith), ?_, ?_, ?_, ?_⟩
    · rw [max_eq_left ((div_le_div_iff_of_pos_right hm).mpr (by linarith)),
        max_eq_right ((div_le_div_iff_of_pos_right hm).mpr (by linarith))]
    · linarith [div_nonpos_of_nonpos_of_nonneg hcm hm.le]
    · rw [hperm, normalized_invariant (hm'.symm ▸ hm.ne'), hm']
    · rw [div_left_inj₀ hm.ne']
      constructor <;> intro hh <;> linarith
    · intro hh
      have := (div_eq_zero_iff.mp hh.2).resolve_right hm.ne'
      linarith

theorem ordered_residual {a b c h : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hh : 0 < h) (he : shape a b c = h^2) :
    0 ≤ residual h (lvur3 a b c) ∧ (residual h (lvur3 a b c) = 0 ↔ 2*b = a+c) := by
  obtain ⟨d,w,hl,hw,hwd,hd,hs,heq,_⟩ := ordered_shape_data hc hcb hba (he ▸ sq_pos_of_pos hh)
  have hw₂ : w^2 ≤ |d|^2 := pow_le_pow_left₀ hw hwd 2
  rw [sq_abs] at hw₂
  obtain ⟨hpos,hiff⟩ := reduced_residual hd hw₂ (hs.symm.trans he)
  rw [← hl]
  refine ⟨hpos,hiff.trans ?_⟩
  rw [← heq, ← sq_abs d]
  constructor
  · intro hs
    exact (sq_eq_sq₀ hw (abs_nonneg d)).mp hs
  · intro hs
    rw [hs]
end VUFBounds
