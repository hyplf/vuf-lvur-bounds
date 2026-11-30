import VUFBounds.Composition
import VUFBounds.Phasors
noncomputable section
namespace VUFBounds
open Real ComplexConjugate

def cis (t : ℝ) : ℂ := ⟨cos t,sin t⟩

private theorem cis_add (x y : ℝ) : cis (x+y)=cis x*cis y := by
  apply Complex.ext <;> simp [cis,cos_add,sin_add,Complex.mul_re,Complex.mul_im,add_comm]

private theorem cis_conj (x : ℝ) : conj (cis x)=cis (-x) := by
  apply Complex.ext <;> simp [cis]

theorem cis_norm (x : ℝ) : ‖cis x‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change cos x*cos x+sin x*sin x=1^2
  linear_combination sin_sq_add_cos_sq x

private theorem polar_diff_sq (a b x : ℝ) : ‖(a:ℂ)*cis x-b‖^2 = a^2+b^2-2*a*b*cos x := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,cis]
  linear_combination a^2*sin_sq_add_cos_sq x

/-- The common determinant cancels when the ratio of the two inverse channels is formed. -/
theorem inverse_channels (A B P Q : ℂ) :
    conj A*(A*P+B*conj Q)-B*conj (A*Q+B*conj P) = ((‖A‖:ℂ)^2-(‖B‖:ℂ)^2)*P ∧
    conj A*(A*Q+B*conj P)-B*conj (A*P+B*conj Q) = ((‖A‖:ℂ)^2-(‖B‖:ℂ)^2)*Q := by
  rw [← Complex.conj_mul' A,← Complex.mul_conj' B]
  simp only [map_add,map_mul,starRingEnd_self_apply]
  constructor <;> ring

/-- Measured positive magnitude normalized to one. The inverse leakage B/conj A
has magnitude r and phase δ; α is the common measured rotation and φ the relative phase. -/
def trueRatio (r δ v φ α : ℝ) :=
  let b := (r:ℂ)*cis δ
  let P := cis α
  let Q := (v:ℂ)*cis (α+φ)
  ‖Q-b*conj P‖/‖P-b*conj Q‖

theorem inverse_rotation (r δ v φ α : ℝ) :
    trueRatio r δ v φ α = mixed r v (cos (2*α+φ-δ)) := by
  let x := 2*α+φ-δ
  have hN : (v:ℂ)*cis (α+φ)-(r:ℂ)*cis δ*conj (cis α) =
      cis (δ-α)*((v:ℂ)*cis x-r) := by
    rw [cis_conj, mul_sub,show cis (δ-α)*((v:ℂ)*cis x) = v*(cis (δ-α)*cis x) by ring,
      ← cis_add,show δ-α+x=α+φ by dsimp [x]; ring,
      show (r:ℂ)*cis δ*cis (-α)=r*(cis δ*cis (-α)) by ring,← cis_add]
    congr 1
    ring_nf
  have hD : cis α-(r:ℂ)*cis δ*conj ((v:ℂ)*cis (α+φ)) =
      cis (δ-α-φ)*(cis x-(r*v:ℝ)) := by
    rw [map_mul,Complex.conj_ofReal,cis_conj,mul_sub,← cis_add,show δ-α-φ+x=α by dsimp [x]; ring,
      show (r:ℂ)*cis δ*(v*cis (-(α+φ)))=(r*v:ℂ)*(cis δ*cis (-(α+φ))) by ring,← cis_add,
      show δ+ -(α+φ)=δ-α-φ by ring,Complex.ofReal_mul]
    ring
  unfold trueRatio
  dsimp only
  rw [hN,hD,norm_mul,norm_mul,cis_norm,cis_norm,one_mul,one_mul]
  have hnum := polar_diff_sq v r x
  have hden := polar_diff_sq 1 (r*v) x
  simp only [Complex.ofReal_one,one_mul,mul_one,one_pow] at hden
  unfold mixed
  change _ = sqrt ((v^2+r^2-2*v*r*cos x)/(1+(v*r)^2-2*v*r*cos x))
  rw [← hnum,show 1+(v*r)^2-2*v*r*cos x = 1+(r*v)^2-2*(r*v)*cos x by ring,← hden,
    sqrt_div (sq_nonneg _) _,sqrt_sq (norm_nonneg _),sqrt_sq (norm_nonneg _)]

theorem rotation_range {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (r δ v φ : ℝ) :
    ∃ α, trueRatio r δ v φ α=mixed r v t := by
  refine ⟨(arccos t-φ+δ)/2,?_⟩
  rw [inverse_rotation,show 2*((arccos t-φ+δ)/2)+φ-δ=arccos t by ring,cos_arccos ht.1 ht.2]

def invCap (l : ℝ) := if l < 1/2 then uPlus l else 1

private theorem measured_interval {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) (v : ℝ) :
    (0 ≤ v ∧ v < 1 ∧ ∃ φ, lvur v φ=l) ↔ uMinus l ≤ v ∧ v ≤ invCap l ∧ v < 1 := by
  rcases hl.eq_or_lt with he|hp
  · subst l
    have hm : uMinus 0=0 := by norm_num [uMinus,fromH,highH]
    have hc : invCap 0=0 := by norm_num [invCap,uPlus,fromH,lowH]
    rw [hm,hc]
    constructor
    · rintro ⟨hv,hv1,φ,hφ⟩
      exact ⟨hv,((balance_iff hv hv1 φ).mp hφ).le,hv1⟩
    · rintro ⟨hv,hv0,hv1⟩
      exact ⟨hv,hv1,0,(balance_iff hv hv1 _).mpr (le_antisymm hv0 hv)⟩
  · have mpos := (fromH_spec (highH_spec hp hl1).1 (highH_spec hp hl1).2.1).1
    by_cases hh : l < 1/2
    · rw [invCap,ite_eq_left hh]
      constructor
      · rintro ⟨hv,hv1,φ,hφ⟩
        have hne : v ≠ 0 := by intro he; have := (balance_iff hv hv1 φ).mpr he; linarith
        exact ⟨((inverse_closed hp hh _).mp ⟨lt_of_le_of_ne hv hne.symm,hv1,φ,hφ⟩).1,
          ((inverse_closed hp hh _).mp ⟨lt_of_le_of_ne hv hne.symm,hv1,φ,hφ⟩).2,hv1⟩
      · rintro ⟨hm,hq,_⟩
        obtain ⟨hv,hv1,hs⟩ := (inverse_closed hp hh _).mpr ⟨hm,hq⟩
        exact ⟨hv.le,hv1,hs⟩
    · rw [invCap,ite_eq_right hh]
      constructor
      · rintro ⟨hv,hv1,φ,hφ⟩
        have hne : v ≠ 0 := by intro he; have := (balance_iff hv hv1 φ).mpr he; linarith
        exact ⟨((inverse_half_open (le_of_not_gt hh) hl1 _).mp
          ⟨lt_of_le_of_ne hv hne.symm,hv1,φ,hφ⟩).1,hv1.le,hv1⟩
      · rintro ⟨hm,_,hv1⟩
        exact ⟨mpos.le.trans hm,hv1,((inverse_half_open (le_of_not_gt hh) hl1 _).mpr ⟨hm,hv1⟩).2.2⟩

/-- Corollary 11 for every measured LVUR, fixed leakage phase, and unknown common rotation.
The strict last inequality excludes the unattainable upper cap when invCap l = 1. -/
theorem measured_true_interval {r l : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hl : 0 ≤ l)
    (hl1 : l < 1) (δ y : ℝ) :
    (∃ v φ α : ℝ, 0 ≤ v ∧ v < 1 ∧ lvur v φ=l ∧ trueRatio r δ v φ α=y) ↔
      mixLow r (nearest (uMinus l) (invCap l) r) ≤ y ∧ y ≤ mixHigh r (invCap l) ∧ y < 1 := by
  have hb : 0 ≤ uMinus l ∧ uMinus l < 1 ∧ uMinus l ≤ invCap l ∧ invCap l ≤ 1 := by
    rcases hl.eq_or_lt with he|hl'
    · subst l
      norm_num [uMinus,uPlus,invCap,fromH,highH,lowH]
    · have hm := fromH_spec (highH_spec hl' hl1).1 (highH_spec hl' hl1).2.1
      refine ⟨hm.1.le,hm.2.1,?_⟩
      unfold invCap
      split_ifs with hh
      · exact ⟨(inverse_endpoints hl' hh).1.le,(fromH_spec (lowH_spec hl' hh).1
          ((lowH_spec hl' hh).2.1.trans (highH_spec hl' hl1).2.1)).2.1.le⟩
      · exact ⟨hm.2.1.le,le_rfl⟩
  rw [← composed_interval hr hr1 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2]
  constructor
  · rintro ⟨v,φ,α,hv,hv1,hφ,he⟩
    have hm := (measured_interval hl hl1 v).mp ⟨hv,hv1,φ,hφ⟩
    exact ⟨v,hm.1,hm.2.1,hv1,cos (2*α+φ-δ),⟨neg_one_le_cos _,cos_le_one _⟩,
      (inverse_rotation r δ v φ α).symm.trans he⟩
  · rintro ⟨v,hv,hvq,hv1,t,ht,he⟩
    obtain ⟨hv₀,_,φ,hφ⟩ := (measured_interval hl hl1 v).mpr ⟨hv,hvq,hv1⟩
    obtain ⟨α,ha⟩ := rotation_range ht r δ v φ
    exact ⟨v,φ,α,hv₀,hv1,hφ,ha.trans he⟩
end VUFBounds
