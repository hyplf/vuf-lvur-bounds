import VUFBounds.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
namespace VUFBounds
open Real

def omega : ℂ := ⟨-1/2, sqrt 3/2⟩
def omegaBar : ℂ := ⟨-1/2, -(sqrt 3/2)⟩
def negSeq (u φ : ℝ) : ℂ := ⟨u*cos φ,u*sin φ⟩
def lineA (q : ℂ) : ℂ := 1+q
def lineB (q : ℂ) : ℂ := omegaBar+q*omega
def lineC (q : ℂ) : ℂ := omega+q*omegaBar
def lineLVUR (q : ℂ) := lvur3 ‖lineA q‖ ‖lineB q‖ ‖lineC q‖

theorem zero_sequence_free (q : ℂ) : lineA q+lineB q+lineC q = 0 := by
  have hw : (1:ℂ)+omega+omegaBar=0 := by
    apply Complex.ext <;> norm_num [omega,omegaBar]
  calc
    _ = (1+q)*(1+omega+omegaBar) := by unfold lineA lineB lineC; ring
    _ = 0 := by rw [hw,mul_zero]

theorem negSeq_norm {u : ℝ} (hu : 0 ≤ u) (φ : ℝ) : ‖negSeq u φ‖=u := by
  apply (sq_eq_sq₀ (norm_nonneg _) hu).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (u*cos φ)*(u*cos φ)+(u*sin φ)*(u*sin φ)=u^2
  linear_combination u^2 * sin_sq_add_cos_sq φ

theorem phasor_magnitudes {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    ‖lineA (negSeq u φ)‖ = mag u φ ∧ ‖lineB (negSeq u φ)‖ = midMag u φ ∧
      ‖lineC (negSeq u φ)‖ = lastMag u φ := by
  have hs : (sqrt 3)^2 = (3:ℝ) := sq_sqrt (by norm_num)
  refine ⟨?_,?_,?_⟩ <;>
    apply (sq_eq_sq₀ (norm_nonneg _) (magnitude_pos hu h1 _).le).mp <;>
    rw [Complex.sq_norm,Complex.normSq_apply,magnitude_sq hu h1] <;>
    simp only [lineA,lineB,lineC,omega,omegaBar,negSeq,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,
      mid_cos,last_cos] <;>
    ring_nf <;> (try rw [hs]) <;> linear_combination u^2 * sin_sq_add_cos_sq φ

theorem lineLVUR_eq {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lineLVUR (negSeq u φ) = lvur u φ := by
  obtain ⟨ha,hb,hc⟩ := phasor_magnitudes hu h1 φ
  simp only [lineLVUR,lvur,ha,hb,hc,midMag,lastMag]

theorem exists_LVUR_gt_VUF :
    ∃ q : ℂ, ‖q‖ = (5:ℝ)/16 ∧ lineA q+lineB q+lineC q = 0 ∧ ‖q‖ < lineLVUR q := by
  let u : ℝ := 5/16
  have hu : 0 < u := by norm_num [u]
  have h1 : u < 1 := by norm_num [u]
  have he : lvur u (π/3) = upper u := (div_left_inj₀ hu.ne').mp (upper_attained hu h1)
  have hs : s u = 19/16 := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by norm_num)).mp
    rw [sq_sqrt (by positivity)]
    norm_num [u]
  refine ⟨negSeq u (π/3),negSeq_norm hu.le _,zero_sequence_free _,?_⟩
  rw [negSeq_norm hu.le,lineLVUR_eq hu h1,he,upper,hs]
  norm_num [u]

theorem exists_VUF_gt_two_div_sqrt_three_LVUR :
    ∃ q : ℂ, ‖q‖ = (1:ℝ)/2 ∧ lineA q+lineB q+lineC q = 0 ∧
      (2/sqrt 3)*lineLVUR q < ‖q‖ := by
  let u : ℝ := 1/2
  have hu : 0 < u := by norm_num [u]
  have h1 : u < 1 := by norm_num [u]
  obtain ⟨θ,_,he⟩ := lower_attained_sector hu h1
  have hr := (lower_root hu h1).2
  have hh : hRatio u = 3/5 := by norm_num [hRatio,u]
  have hs : 0 < sqrt (3:ℝ) := by positivity
  have hs2 : (sqrt 3)^2 = (3:ℝ) := sq_sqrt (by norm_num)
  have hpos : 0 < residual (hRatio u) (sqrt 3/4) := by
    rw [hh]
    norm_num [residual,div_pow,hs2]
  have hlt : lower u < sqrt 3/4 := by
    by_contra! hn
    rcases hn.eq_or_lt with h|h
    · rw [h,hr] at hpos
      linarith
    · linarith [residual_strictMono (h:=hRatio u) (show 0 ≤ sqrt 3/4 by positivity) h]
  refine ⟨negSeq u θ,negSeq_norm hu.le _,zero_sequence_free _,?_⟩
  rw [negSeq_norm hu.le,lineLVUR_eq hu h1,he,div_mul_eq_mul_div,div_lt_iff₀ hs]
  dsimp [u]
  linarith
end VUFBounds

namespace VUFBounds
open ComplexConjugate

theorem omega_relations : omega^2=omegaBar ∧ omega*omegaBar=1 ∧ conj omega=omegaBar := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · apply Complex.ext <;> simp [omega,omegaBar,pow_two,Complex.mul_re,Complex.mul_im] <;> nlinarith
  · constructor <;> apply Complex.ext <;> simp [omega,omegaBar,Complex.mul_re,Complex.mul_im] <;> nlinarith

/-- Cyclic line differences of phase-to-neutral phasors preserve VUF. -/
theorem cyclic_line_ratio (P Q : ℂ) : ‖Q*(1-omega)‖/‖P*(1-omegaBar)‖=‖Q‖/‖P‖ := by
  have hr : ‖1-omegaBar‖=‖1-omega‖ := by
    rw [← omega_relations.2.2,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
  have hn : (1:ℂ)-omega ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    norm_num [omega] at hh
  rw [norm_mul,norm_mul,hr]
  exact mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hn)

theorem conjugation_reciprocal (P Q : ℂ) :
    conj (P+Q)=conj Q+conj P ∧
    conj (P*omegaBar+Q*omega)=conj Q*omegaBar+conj P*omega ∧
    conj (P*omega+Q*omegaBar)=conj Q*omega+conj P*omegaBar ∧
    ‖conj P‖/‖conj Q‖=(‖Q‖/‖P‖)⁻¹ := by
  have ho := omega_relations.2.2
  have hb : conj omegaBar=omega := by rw [← ho,starRingEnd_self_apply]
  simp only [map_add,map_mul,ho,hb,Complex.norm_conj,inv_div]
  exact ⟨add_comm _ _,add_comm _ _,add_comm _ _,trivial⟩
end VUFBounds
