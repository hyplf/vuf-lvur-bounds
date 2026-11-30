import VUFBounds.Inverse
noncomputable section
namespace VUFBounds
open Real

def kOf (u : ℝ) := (s u-1)/u
def uOf (k : ℝ) := (2*k-1)/(1-k^2)
def kGain (k : ℝ) := 2*(1+k)^2*(1-k)/(2-k)^2
def kStar : ℝ := (7-sqrt 33)/2
def uStar := uOf kStar

theorem gain_parameter {u : ℝ} (hu : 0 < u) :
    1/2 < kOf u ∧ kOf u < 1 ∧ u=uOf (kOf u) ∧ g u=kGain (kOf u) := by
  let k := kOf u
  have hk : k*u=s u-1 := div_mul_cancel₀ _ hu.ne'
  have hs : (s u)^2=1+u+u^2 := sq_sqrt (by positivity)
  have hp : 0 < s u := sqrt_pos_of_pos (by positivity)
  have hk₀ : 1/2 < k := by
    apply (lt_div_iff₀ hu).mpr
    nlinarith [sq_pos_of_pos hu,sq_nonneg (s u-(1+u/2)),sq_nonneg (s u+(1+u/2)),
      mul_pos (show 0 < 1+u/2+s u by linarith) (show 0 < u by assumption)]
  have hk₁ : k < 1 := by
    apply (div_lt_iff₀ hu).mpr
    nlinarith [sq_nonneg (s u-(1+u))]
  have hsq : 0 < 1-k^2 := by nlinarith [mul_pos (sub_pos.mpr hk₁) (show 0 < 1+k by linarith)]
  have hs' : s u=1+k*u := by linarith
  rw [hs'] at hs
  have hinv : u=uOf k := by
    apply (eq_div_iff hsq.ne').mpr
    apply (mul_left_cancel₀ hu.ne')
    linear_combination -hs
  refine ⟨hk₀,hk₁,hinv,?_⟩
  change g u=kGain k
  unfold g upper
  rw [hs',hinv]
  unfold uOf kGain
  have h₂ : 0 < 2*k-1 := by linarith
  have h₃ : 0 < 2-k := by linarith
  have hid : 2*(1+k*((2*k-1)/(1-k^2)))+(1-(2*k-1)/(1-k^2))=(2-k)^2/(1-k^2) := by
    field_simp
    ring
  rw [hid]
  field_simp
  ring

private theorem kstar_mem : 1/2 < kStar ∧ kStar < 2/3 := by
  have hs := sq_sqrt (show (0:ℝ) ≤ 33 by norm_num)
  have hp := sqrt_nonneg (33:ℝ)
  unfold kStar
  constructor <;> nlinarith

private theorem kstar_quadratic : kStar^2-7*kStar+4=0 := by
  unfold kStar
  linear_combination (sq_sqrt (show (0:ℝ) ≤ 33 by norm_num))/4

theorem gain_at_star : 0 < uStar ∧ uStar < 1 ∧ kOf uStar=kStar ∧ g uStar=kGain kStar := by
  obtain ⟨h₀,h₁⟩ := kstar_mem
  have hd : 0 < 1-kStar^2 := by nlinarith [mul_pos (show 0 < 1-kStar by linarith) (show 0 < 1+kStar by linarith)]
  have he : uStar*(1-kStar^2)=2*kStar-1 := div_mul_cancel₀ _ hd.ne'
  have hu : 0 < uStar := div_pos (by linarith) hd
  have hu₁ : uStar < 1 := by
    apply (div_lt_one hd).mpr
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 2/3+kStar by linarith)]
  have hsq : (s uStar)^2=1+uStar+uStar^2 := sq_sqrt (by positivity)
  have hs : s uStar=1+kStar*uStar := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by nlinarith [mul_pos (show 0 < kStar by linarith) hu])).mp
    change (s uStar)^2=(1+kStar*uStar)^2
    linear_combination hsq + uStar*he
  have hk : kOf uStar=kStar := (div_eq_iff hu.ne').mpr (by linarith)
  exact ⟨hu,hu₁,hk,(gain_parameter hu).2.2.2.trans (congrArg kGain hk)⟩

theorem exact_universal_multiplier {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lvur u φ/u ≤ kGain kStar := by
  obtain ⟨hk₀,hk₁,_,hg⟩ := gain_parameter hu
  apply (upper_bound hu h1 φ).trans
  rw [hg]
  let x := kOf u
  have hstar := kstar_mem
  have hden : 0 < 2-x := by change 0 < 2-kOf u; linarith
  have hden' : 0 < 2-kStar := by linarith [hstar.2]
  change kGain x ≤ kGain kStar
  unfold kGain
  apply (div_le_div_iff₀ (sq_pos_of_pos hden) (sq_pos_of_pos hden')).mpr
  have hfac : 0 ≤ (kStar-x)^2*(6*kStar*x-12*kStar+18) := by
    apply mul_nonneg (sq_nonneg _)
    have hx : 0 < x := by change 0 < kOf u; linarith
    nlinarith [mul_pos (show 0 < kStar by linarith [hstar.1]) hx,hstar.2]
  have hid : 2*(1+kStar)^2*(1-kStar)*(2-x)^2-2*(1+x)^2*(1-x)*(2-kStar)^2 =
      (kStar-x)^2*(6*kStar*x-12*kStar+18) := by
    linear_combination (-2*kStar*x^2 + 2*kStar*x + 4*kStar + 2*x^3 - 2*x^2 - 4*x)*kstar_quadratic
  linarith

theorem universal_multiplier_attained : lvur uStar (π/3)/uStar=kGain kStar := by
  obtain ⟨hu,h₁,_,hg⟩ := gain_at_star
  exact (upper_attained hu h₁).trans hg
end VUFBounds
