import VUFBounds.Inverse
noncomputable section
namespace VUFBounds
open Real

def minAngle (u : ℝ) := turn - arccos (-(1+u^2)*(lower u)^2/(u*(3+2*(lower u)^2)))

theorem ap_sides {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) (hap : 2*b=a+c) :
    a=b*(1+lvur3 a b c) ∧ c=b*(1-lvur3 a b c) := by
  have hm : mean3 a b c = b := by unfold mean3; linarith
  have hb : 0 < b := hc.trans_le hcb
  have hd : |a-b|/b = (a-b)/b := by rw [abs_of_nonneg (sub_nonneg.mpr hba)]
  have hc' : |c-b|/b = (a-b)/b := by rw [abs_of_nonpos (sub_nonpos.mpr hcb)]; congr 1; linarith
  have hl : lvur3 a b c = (a-b)/b := by
    simp only [lvur3,hm,hd,hc',sub_self,abs_zero,zero_div,
      max_eq_left (div_nonneg (sub_nonneg.mpr hba) hb.le),max_self]
  rw [hl]
  constructor <;> field_simp <;> linarith

theorem sector_min_angle {u θ : ℝ} (hu : 0 < u) (h1 : u < 1) (ht : θ ∈ Set.Icc 0 (π/3))
    (he : lvur u θ = lower u) : θ = minAngle u := by
  have hap := (sector_lower_equality hu h1 ht).2.mp he
  obtain ⟨hcb,hba⟩ := sector_order hu ht
  have hc : 0 < lastMag u θ := magnitude_pos hu h1 _
  obtain ⟨ha,hc'⟩ := ap_sides hc hcb hba hap
  change mag u θ = midMag u θ*(1+lvur u θ) at ha
  change lastMag u θ = midMag u θ*(1-lvur u θ) at hc'
  rw [he] at ha hc'
  have hs := sum_magnitude_sq hu h1 θ
  rw [ha,hc'] at hs
  have hm : (midMag u θ)^2 = 1+u^2+2*u*cos (turn-θ) := by
    rw [← cos_neg (turn-θ),show -(turn-θ)=θ-turn by ring]
    exact magnitude_sq hu h1 _
  simp only [mul_pow,hm] at hs
  have hcos : cos (turn-θ) = -(1+u^2)*(lower u)^2/(u*(3+2*(lower u)^2)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination hs / 2
  have hθ : arccos (cos (turn-θ)) = turn-θ := arccos_cos (by dsimp [turn]; linarith [ht.2,pi_pos])
    (by dsimp [turn]; linarith [ht.1,pi_pos])
  rw [hcos] at hθ
  unfold minAngle
  linarith

theorem min_angle_attained {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    minAngle u ∈ Set.Icc 0 (π/3) ∧ lvur u (minAngle u) = lower u := by
  obtain ⟨θ,ht,he⟩ := lower_attained_sector hu h1
  simpa only [← sector_min_angle hu h1 ht he] using And.intro ht he

theorem lower_equality_angles {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lvur u φ = lower u ↔ ∃ k : ℤ, φ=minAngle u+k*turn ∨ φ= -minAngle u+k*turn := by
  constructor
  · intro he
    obtain ⟨θ,k,ht,hk⟩ := sector_representative φ
    rw [lvur_of_representative u k hk] at he
    rw [sector_min_angle hu h1 ht he] at hk
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    rw [lvur_of_representative u k hk]
    exact (min_angle_attained hu h1).2

theorem reduced_top_equality {d w : ℝ} (hd : 0 < 1-2*d) (hl : 0 < |d|) (hl1 : |d| < 1)
    (he : reducedShape d w = topShape |d|) : d < 0 ∧ w = 0 := by
  have ht : 0 < topShape |d| := by unfold topShape; positivity
  have hden : (1+d^2/2)^2 ≤ (1+d^2/2+w^2/6)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg w]) 2
  have hc := (div_eq_iff (show (1+d^2/2+w^2/6)^2 ≠ 0 by positivity)).mp he
  have hh : topShape |d| * (1+d^2/2)^2 = (1+2*|d|)*(1-|d|)^2 := by
    unfold topShape
    rw [sq_abs,div_mul_cancel₀ _ (by positivity)]
  have hn := mul_le_mul_of_nonneg_left hden ht.le
  rw [hh,← hc] at hn
  by_cases hp : 0 ≤ d
  · rw [abs_of_nonneg hp] at hl hn
    nlinarith [mul_pos hl (sq_pos_of_pos hl),mul_nonneg hd.le (sq_nonneg w)]
  · rw [abs_of_neg (lt_of_not_ge hp)] at hn
    refine ⟨lt_of_not_ge hp,?_⟩
    by_contra hw
    nlinarith [mul_pos hd (sq_pos_of_ne_zero hw)]

theorem sector_max_angle {u θ : ℝ} (hu : 0 < u) (h1 : u < 1) (ht : θ ∈ Set.Icc 0 (π/3))
    (he : lvur u θ = upper u) : θ=π/3 := by
  obtain ⟨hcb,hba⟩ := sector_order hu ht
  have hc : 0 < lastMag u θ := magnitude_pos hu h1 _
  have hi := magnitude_invariant hu h1 θ
  obtain ⟨d,w,hl,_,_,hd,hs,_,heq⟩ := ordered_shape_data hc hcb hba (hi ▸ sq_pos_of_pos (hRatio_mem hu h1).1)
  change |d| = lvur u θ at hl
  rw [he] at hl
  obtain ⟨hpos,hlt⟩ := upper_mem hu h1
  have hrig := reduced_top_equality hd (hl.symm ▸ hpos) (hl.symm ▸ hlt)
    (hs.symm.trans (hi.trans (hl.symm ▸ (upper_invariant hu h1).symm)))
  have hab := heq hrig
  have hm := magnitude_sq hu h1 θ
  rw [hab] at hm
  have hm' : (midMag u θ)^2 = 1+u^2+2*u*cos (θ-turn) := magnitude_sq hu h1 _
  have hcos : cos θ=cos (turn-θ) := by
    rw [← cos_neg (turn-θ),show -(turn-θ)=θ-turn by ring]
    apply (mul_left_cancel₀ hu.ne')
    linarith
  by_contra! hn
  have hlt' := cos_lt_cos_of_nonneg_of_le_pi ht.1
    (show turn-θ ≤ π by dsimp [turn]; linarith [ht.1,pi_pos])
    (show θ < turn-θ by dsimp [turn]; linarith [lt_of_le_of_ne ht.2 hn])
  linarith

theorem upper_equality_angles {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lvur u φ = upper u ↔ ∃ k : ℤ, φ=π/3+k*turn := by
  constructor
  · intro he
    obtain ⟨θ,k,ht,hk⟩ := sector_representative φ
    rw [lvur_of_representative u k hk] at he
    rw [sector_max_angle hu h1 ht he] at hk
    rcases hk with hk|hk
    · exact ⟨k,hk⟩
    · refine ⟨k-1,?_⟩
      rw [hk,Int.cast_sub,Int.cast_one]
      unfold turn
      ring
  · rintro ⟨k,hk⟩
    rw [lvur_of_representative u k (Or.inl hk)]
    exact (div_left_inj₀ hu.ne').mp (upper_attained hu h1)
end VUFBounds
