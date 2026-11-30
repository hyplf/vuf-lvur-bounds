import VUFBounds.Certificates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace VUFBounds
open Real

theorem kGain_derivative {x : ℝ} (hx : x < 2) :
    HasDerivAt kGain (2*(1+x)*(x^2-7*x+4)/(2-x)^3) x := by
  have h : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id _
  have hd : (2-x)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hx.ne')
  have hn := ((((h.const_add 1).fun_pow 2).const_mul 2).mul (h.const_sub 1)).div
    ((h.const_sub 2).fun_pow 2) hd
  convert hn using 1
  · rfl
  · simp only [Pi.mul_apply]
    field_simp [sub_ne_zero.mpr hx.ne']
    ring

theorem kGain_increasing : StrictMonoOn kGain (Set.Icc (1/2:ℝ) kStar) := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have hp := sqrt_nonneg (33:ℝ)
  have hmax : kStar < 1 := by unfold kStar; nlinarith
  have hroot : kStar^2-7*kStar+4=0 := by unfold kStar; linear_combination hs/4
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun x hx => (kGain_derivative (show x < 2 by linarith [hx.2])).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(kGain_derivative (show x < 2 by linarith [hx.2])).deriv]
    have hq : 0 < x^2-7*x+4 := by
      nlinarith only [hroot,mul_pos (sub_pos.mpr hx.2) (show 0 < 7-x-kStar by linarith [hx.2])]
    exact div_pos (mul_pos (by linarith [hx.1]) hq) (pow_pos (by linarith [hx.2]) _)

theorem kGain_decreasing : StrictAntiOn kGain (Set.Icc kStar 1) := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have hp := sqrt_nonneg (33:ℝ)
  have hmin : 0 < kStar := by unfold kStar; nlinarith
  have hroot : kStar^2-7*kStar+4=0 := by unfold kStar; linear_combination hs/4
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x hx => (kGain_derivative (show x < 2 by linarith [hx.2])).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(kGain_derivative (show x < 2 by linarith [hx.2])).deriv]
    have hq : x^2-7*x+4 < 0 := by
      nlinarith only [hroot,mul_pos (sub_pos.mpr hx.1) (show 0 < 7-x-kStar by linarith [hx.1,hx.2])]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith [hx.1]) hq) (pow_pos (by linarith [hx.2]) _)

private theorem uOf_mono {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : uOf x < uOf y := by
  have hd {k : ℝ} (hk : 0 < k) (hk' : k < 1) : 0 < 1-k^2 := by
    nlinarith [mul_pos (sub_pos.mpr hk') (show 0 < 1+k by positivity)]
  apply (div_lt_div_iff₀ (hd hx (hxy.trans hy)) (hd (hx.trans hxy) hy)).mpr
  nlinarith only [mul_pos (sub_pos.mpr hxy)
    (show 0 < 2+2*x*y-x-y by nlinarith [mul_pos hx (hx.trans hxy),hxy,hy])]

theorem kOf_increasing {x y : ℝ} (hx : 0 < x) (hxy : x < y) : kOf x < kOf y := by
  obtain ⟨hx',hx₁,ex,_⟩ := gain_parameter hx
  obtain ⟨hy',_,ey,_⟩ := gain_parameter (hx.trans hxy)
  by_contra! hn
  rcases hn.eq_or_lt with h|h
  · rw [ex,ey,h] at hxy
    exact hxy.false
  · linarith [uOf_mono (show 0 < kOf y by linarith) h hx₁]

theorem operating_gain_increases {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1/20) : g x < g y := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have hp := sqrt_nonneg (33:ℝ)
  have hstar : 3/5 < kStar := by unfold kStar; nlinarith
  obtain ⟨hx',_,_,ex⟩ := gain_parameter hx
  obtain ⟨hy',hy₁,ey,gy⟩ := gain_parameter (hx.trans hxy)
  have hxy' := kOf_increasing hx hxy
  have hk : kOf y ≤ 3/5 := by
    by_contra! hn
    have h := uOf_mono (by norm_num : (0:ℝ)<3/5) hn hy₁
    rw [← ey] at h
    norm_num [uOf] at h
    linarith
  rw [ex,gy]
  exact kGain_increasing ⟨hx'.le,(hxy'.le.trans hk).trans hstar.le⟩ ⟨hy'.le,hk.trans hstar.le⟩ hxy'

theorem five_percent_band {u : ℝ} (hu : 0 < u) (hh : u ≤ 1/20) (φ : ℝ) :
    0.86487531 ≤ lvur u φ/u ∧ lvur u φ/u ≤ 1.01157315 := by
  let z : ℝ := 1/20
  have hz : 0 < z := by norm_num [z]
  have hz1 : z < 1 := by norm_num [z]
  have h1 : u < 1 := by linarith
  have hnum : 0.86487531 ≤ lower z/z := by
    rw [le_div_iff₀ hz]
    by_contra! hn
    have hr := residual_strictMono (h:=hRatio z) (lower_root hz hz1).1.le hn
    rw [(lower_root hz hz1).2] at hr
    norm_num [residual,hRatio,z] at hr
  have hmax : g z ≤ 1.01157315 := by
    have hs : (s z)^2=1+z+z^2 := sq_sqrt (by positivity)
    have hp : 0 < s z := sqrt_pos_of_pos (by positivity)
    have hb : s z ≤ 1.02591422644 := by
      change (s z)^2=1+(1/20:ℝ)+(1/20:ℝ)^2 at hs
      nlinarith
    unfold g upper
    rw [div_le_iff₀ hz,div_le_iff₀ (show 0 < 2*s z+(1-z) by linarith)]
    change _ ≤ 1.01157315*(1/20:ℝ)*(2*s z+(1-(1/20:ℝ)))
    change 2*(s z-(1-(1/20:ℝ))) ≤ _
    linarith
  have hb : lower z/z ≤ lower u/u ∧ g u ≤ g z := by
    rcases hh.eq_or_lt with he|hn
    · change u=z at he
      rw [he]
      exact ⟨le_rfl,le_rfl⟩
    · exact ⟨(lower_gain_decreases hu hn hz1).le,(operating_gain_increases hu hn le_rfl).le⟩
  exact ⟨(hnum.trans hb.1).trans (lower_bound hu h1 φ),((upper_bound hu h1 φ).trans hb.2).trans hmax⟩
end VUFBounds

namespace VUFBounds
open Real

theorem k_parameter_interval {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    kOf u=(1+u)/(1+s u) ∧ kOf u ∈ Set.Ioo (1/2) (sqrt 3-1) := by
  obtain ⟨hk,hk₁,he,_⟩ := gain_parameter hu
  have hs : (s u)^2=1+u+u^2 := sq_sqrt (by positivity)
  have hs₀ : 0 < s u := sqrt_pos_of_pos (by positivity)
  have hr := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hd : 0 < 1-(kOf u)^2 := by nlinarith [mul_pos (sub_pos.mpr hk₁) (show 0 < 1+kOf u by linarith)]
  have hsmall : 2*kOf u-1 < 1-(kOf u)^2 := (div_lt_one hd).mp (he.symm.trans_lt h1)
  refine ⟨?_,hk,?_⟩
  · unfold kOf
    apply (div_eq_div_iff hu.ne' (by positivity)).mpr
    linarith
  · nlinarith [sqrt_nonneg (3:ℝ)]

theorem k_parameter_onto {k : ℝ} (hk : k ∈ Set.Ioo (1/2) (sqrt 3-1)) :
    0 < uOf k ∧ uOf k < 1 ∧ kOf (uOf k)=k := by
  obtain ⟨hlo,hhi⟩ := hk
  have hs3 := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hr := sqrt_nonneg (3:ℝ)
  have hk1 : k < 1 := by nlinarith
  have hd : 0 < 1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)]
  let u := uOf k
  have he : u*(1-k^2)=2*k-1 := div_mul_cancel₀ _ hd.ne'
  have hu : 0 < u := div_pos (by linarith) hd
  have hu1 : u < 1 := (div_lt_one hd).mpr (by
    nlinarith [mul_pos (sub_pos.mpr hhi) (show 0 < sqrt 3+1+k by linarith)])
  have hs : (s u)^2=1+u+u^2 := sq_sqrt (by positivity)
  have hsq : (s u)^2=(1+k*u)^2 := by linear_combination hs+u*he
  have hs' := (sq_eq_sq₀ (show 0 ≤ s u from sqrt_nonneg _) (show 0 ≤ 1+k*u by
    nlinarith [mul_pos (show 0 < k by linarith) hu])).mp hsq
  exact ⟨hu,hu1,(div_eq_iff hu.ne').mpr (by linarith)⟩

theorem optimum_decimals :
    0.42153516540862 ≤ uStar ∧ uStar ≤ 0.42153516540864 ∧
      1.04754727797957 ≤ kGain kStar ∧ kGain kStar ≤ 1.04754727797959 := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have hp := sqrt_nonneg (33:ℝ)
  have hk₀ : 0.6277186767309856 ≤ kStar := by unfold kStar; nlinarith
  have hk₁ : kStar ≤ 0.6277186767309857 := by unfold kStar; nlinarith
  have hz : kStar^2-7*kStar+4=0 := by unfold kStar; linear_combination hs/4
  have hd : 0 < 1-kStar^2 := by nlinarith [mul_pos (show 0 < 1-kStar by linarith) (show 0 < 1+kStar by linarith)]
  have hu : uStar=1/2-kStar/8 := by
    apply (div_eq_iff hd.ne').mpr
    linear_combination (-kStar/8-3/8)*hz
  have hg : kGain kStar=9/2-11*kStar/2 := by
    apply (div_eq_iff (sq_pos_of_pos (show 0 < 2-kStar by linarith)).ne').mpr
    linear_combination (7*kStar/2-4)*hz
  rw [hu,hg]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
end VUFBounds
