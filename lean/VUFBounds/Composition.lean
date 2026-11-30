import VUFBounds.Inverse
noncomputable section
namespace VUFBounds
open Real

def mixLow (r v : ℝ) := |v-r|/(1-v*r)
def mixHigh (r v : ℝ) := (v+r)/(1+v*r)
def mixed (r v t : ℝ) := sqrt ((v^2+r^2-2*v*r*t)/(1+(v*r)^2-2*v*r*t))
def nearest (p q r : ℝ) := min q (max p r)

private theorem mix_den {r v : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : v ≤ 1) : 0 < 1-v*r := by
  linarith [mul_le_mul_of_nonneg_right hv hr]

private theorem denom_pos {r v t : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (ht : t ≤ 1) : 0 < 1+(v*r)^2-2*v*r*t := by
  have h := mix_den hr hr1 hv1
  nlinarith only [sq_pos_of_pos h,mul_nonneg (show 0 ≤ 2*v*r by positivity) (sub_nonneg.mpr ht)]

private theorem mixed_anti {r v x y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hxy : x ≤ y) (hy : y ≤ 1) : mixed r v y ≤ mixed r v x := by
  apply sqrt_le_sqrt
  apply (div_le_div_iff₀ (denom_pos hr hr1 hv hv1 hy) (denom_pos hr hr1 hv hv1 (hxy.trans hy))).mpr
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hv hr) (sub_nonneg.mpr hxy))
    (mul_nonneg (sub_nonneg.mpr hv1) (show 0 ≤ 1+v by positivity)))
    (mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by positivity))
  linarith only [h]

private theorem mixed_endpoints {r v : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    mixed r v 1=mixLow r v ∧ mixed r v (-1)=mixHigh r v := by
  have hd := mix_den hr hr1 hv1
  have hd' : 0 < 1+v*r := by positivity
  unfold mixed mixLow mixHigh
  constructor
  · rw [show v^2+r^2-2*v*r*1=(v-r)^2 by ring,show 1+(v*r)^2-2*v*r*1=(1-v*r)^2 by ring,
      sqrt_div (sq_nonneg _) _,sqrt_sq_eq_abs,sqrt_sq hd.le]
  · rw [show v^2+r^2-2*v*r*(-1)=(v+r)^2 by ring,show 1+(v*r)^2-2*v*r*(-1)=(1+v*r)^2 by ring,
      sqrt_div (sq_nonneg _) _,sqrt_sq (by positivity),sqrt_sq hd'.le]

theorem phase_interval {r v y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∃ t ∈ Set.Icc (-1:ℝ) 1, mixed r v t=y) ↔ mixLow r v ≤ y ∧ y ≤ mixHigh r v := by
  obtain ⟨ha,hb⟩ := mixed_endpoints hr hr1 hv hv1
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [← ha,← hb]
    exact ⟨mixed_anti hr hr1 hv hv1 ht.2 le_rfl,mixed_anti hr hr1 hv hv1 ht.1 ht.2⟩
  · rintro ⟨hl,hh⟩
    have hc : ContinuousOn (mixed r v) (Set.Icc (-1:ℝ) 1) := by
      have hn : Continuous (fun t : ℝ => v^2+r^2-2*v*r*t) := by fun_prop
      have hd : Continuous (fun t : ℝ => 1+(v*r)^2-2*v*r*t) := by fun_prop
      exact (hn.continuousOn.div hd.continuousOn (fun t (ht : t ∈ Set.Icc (-1:ℝ) 1) => (denom_pos hr hr1 hv hv1 ht.2).ne')).sqrt
    exact intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hc ⟨ha.symm ▸ hl,hb.symm ▸ hh⟩

private theorem high_mono {r x y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    mixHigh r x ≤ mixHigh r y := by
  have hy := hx.trans hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy)
    (mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by positivity))]

private theorem high_lt_one {r v : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : 0 ≤ v) (hv1 : v < 1) :
    mixHigh r v < 1 := (div_lt_one (by positivity)).mpr
      (by nlinarith [mul_pos (sub_pos.mpr hr1) (sub_pos.mpr hv1)])

private theorem low_increasing {r x y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hx : r ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1) : mixLow r x ≤ mixLow r y := by
  simp only [mixLow,abs_of_nonneg (sub_nonneg.mpr hx),abs_of_nonneg (sub_nonneg.mpr (hx.trans hxy))]
  apply (div_le_div_iff₀ (mix_den hr hr1 (hxy.trans hy)) (mix_den hr hr1 hy)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by positivity))]

private theorem low_decreasing {r x y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hxy : x ≤ y)
    (hy : y ≤ r) : mixLow r y ≤ mixLow r x := by
  simp only [mixLow,abs_of_nonpos (sub_nonpos.mpr hy),abs_of_nonpos (sub_nonpos.mpr (hxy.trans hy))]
  apply (div_le_div_iff₀ (mix_den hr hr1 (hy.trans hr1.le)) (mix_den hr hr1 (hxy.trans (hy.trans hr1.le)))).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ 1+r by positivity))]

private theorem clamp_min {r p q v : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hv : p ≤ v) (hvq : v ≤ q)
    (hq : q ≤ 1) : mixLow r (nearest p q r) ≤ mixLow r v := by
  unfold nearest
  rcases le_total r p with h|h
  · rw [max_eq_left h,min_eq_right (hv.trans hvq)]
    exact low_increasing hr hr1 h hv (hvq.trans hq)
  · rw [max_eq_right h]
    rcases le_total q r with h'|h'
    · rw [min_eq_left h']
      exact low_decreasing hr hr1 hvq h'
    · rw [min_eq_right h']
      simp only [mixLow,sub_self,abs_zero,zero_div]
      exact div_nonneg (abs_nonneg _) (mix_den hr hr1 (hvq.trans hq)).le

/-- Projection of the two attainable intervals, including the excluded cap at one. -/
theorem composed_interval {r p q y : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hp : 0 ≤ p)
    (hp1 : p < 1) (hpq : p ≤ q) (hq : q ≤ 1) :
    (∃ v, p ≤ v ∧ v ≤ q ∧ v < 1 ∧ ∃ t ∈ Set.Icc (-1:ℝ) 1, mixed r v t=y) ↔
      mixLow r (nearest p q r) ≤ y ∧ y ≤ mixHigh r q ∧ y < 1 := by
  let z := nearest p q r
  have hz₀ : p ≤ z := le_min hpq (le_max_left _ _)
  have hz₁ : z ≤ q := min_le_left _ _
  have hz' : z < 1 := (min_le_right _ _).trans_lt (max_lt hp1 hr1)
  constructor
  · rintro ⟨v,hv,hvq,hv1,h⟩
    obtain ⟨ha,hb⟩ := (phase_interval hr hr1 (hp.trans hv) hv1.le).mp h
    exact ⟨(clamp_min hr hr1 hv hvq hq).trans ha,hb.trans (high_mono hr hr1 (hp.trans hv) hvq),
      hb.trans_lt (high_lt_one hr hr1 (hp.trans hv) hv1)⟩
  · rintro ⟨ha,hb,hy⟩
    by_cases h : y ≤ mixHigh r z
    · exact ⟨z,hz₀,hz₁,hz',(phase_interval hr hr1 (hp.trans hz₀) hz'.le).mpr ⟨ha,h⟩⟩
    · have hcont : ContinuousOn (mixHigh r) (Set.Icc z q) := by
        have hn : Continuous (fun v : ℝ => v+r) := by fun_prop
        have hd : Continuous (fun v : ℝ => 1+v*r) := by fun_prop
        exact hn.continuousOn.div hd.continuousOn (fun v hv =>
          (show 0 < 1+v*r by have := (hp.trans hz₀).trans hv.1; positivity).ne')
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc hz₁ hcont ⟨(not_le.mp h).le,hb⟩
      have hv₀ := (hp.trans hz₀).trans hv.1
      have hv₁ := hv.2.trans hq
      have hv' : v < 1 := by
        refine lt_of_le_of_ne hv₁ ?_
        rintro rfl
        have hh : mixHigh r 1=1 := by unfold mixHigh; rw [one_mul,div_self (by positivity)]
        linarith
      exact ⟨v,hz₀.trans hv.1,hv.2,hv',-1,⟨le_rfl,by norm_num⟩,(mixed_endpoints hr hr1 hv₀ hv₁).2.trans he⟩
end VUFBounds
