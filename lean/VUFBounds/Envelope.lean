import VUFBounds.Shapes
import VUFBounds.Sector
noncomputable section
namespace VUFBounds
open Real

def lower (u : ℝ) :=
  let h := hRatio u
  let a := 4*h^2/9
  let b := 4+4*h^2/3
  let c := 1-h^2
  sqrt (2*c/(b+sqrt (b^2+4*a*c)))

theorem lower_root {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    0 < lower u ∧ residual (hRatio u) (lower u) = 0 := by
  let h := hRatio u
  let a := 4*h^2/9
  let b := 4+4*h^2/3
  let c := 1-h^2
  let t := sqrt (b^2+4*a*c)
  obtain ⟨hh,hh1⟩ := hRatio_mem hu h1
  change 0 < h at hh
  change h < 1 at hh1
  have hc : 0 < c := by dsimp [c]; nlinarith [mul_pos (sub_pos.mpr hh1) (show 0 < 1+h by positivity)]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ht : t^2=b^2+4*a*c := sq_sqrt (by positivity)
  have hd : 0 < b+t := add_pos_of_pos_of_nonneg hb (sqrt_nonneg _)
  have hx : 0 < 2*c/(b+t) := by positivity
  change 0 < sqrt (2*c/(b+t)) ∧ residual h (sqrt (2*c/(b+t))) = 0
  refine ⟨sqrt_pos_of_pos hx, ?_⟩
  have hp : a*(2*c/(b+t))^2+b*(2*c/(b+t))-c=0 := by
    field_simp
    linear_combination -c * ht
  unfold residual
  rw [sq_sqrt hx.le]
  dsimp [a,b,c] at hp
  linear_combination hp

theorem lower_lt_half {u : ℝ} (hu : 0 < u) (h1 : u < 1) : lower u < 1/2 := by
  obtain ⟨_,hz⟩ := lower_root hu h1
  have hh := (hRatio_mem hu h1).1
  unfold residual at hz
  by_contra! hn
  nlinarith [mul_pos (sq_pos_of_pos hh) (sq_pos_of_pos (show 0 < 1+2*(lower u)^2/3 by positivity)),
    mul_nonneg (show 0 ≤ lower u-1/2 by linarith) (show 0 ≤ lower u+1/2 by linarith)]

theorem sector_lower_equality {u θ : ℝ} (hu : 0 < u) (h1 : u < 1)
    (ht : θ ∈ Set.Icc 0 (π/3)) :
    lower u ≤ lvur u θ ∧ (lvur u θ = lower u ↔ 2*midMag u θ = mag u θ+lastMag u θ) := by
  obtain ⟨ho₁,ho₂⟩ := sector_order hu ht
  have hp := magnitude_pos hu h1 (θ+turn)
  have ⟨hr,he⟩ := ordered_residual hp ho₁ ho₂ (hRatio_mem hu h1).1 (magnitude_invariant hu h1 θ)
  change 0 ≤ residual (hRatio u) (lvur u θ) at hr
  change residual (hRatio u) (lvur u θ) = 0 ↔ 2*midMag u θ = mag u θ+lastMag u θ at he
  obtain ⟨hl,hz⟩ := lower_root hu h1
  have hlvur : 0 ≤ lvur u θ := by
    apply le_trans _ (le_max_right _ _)
    apply div_nonneg (abs_nonneg _)
    unfold mean3
    linarith [magnitude_pos hu h1 θ, magnitude_pos hu h1 (θ-turn)]
  have hb : lower u ≤ lvur u θ := by
    by_contra! hn
    linarith [residual_strictMono (h:=hRatio u) hlvur hn]
  refine ⟨hb, ?_⟩
  rw [← he]
  constructor
  · rintro h
    rwa [h]
  · intro h
    by_contra! hn
    linarith [residual_strictMono (h:=hRatio u) hl.le (lt_of_le_of_ne hb (Ne.symm hn))]

theorem lower_bound {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lower u / u ≤ lvur u φ / u := by
  obtain ⟨θ,k,ht,hk⟩ := sector_representative φ
  rw [lvur_of_representative u k hk]
  exact div_le_div_of_nonneg_right (sector_lower_equality hu h1 ht).1 hu.le

theorem lower_attained_sector {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    ∃ θ ∈ Set.Icc 0 (π/3), lvur u θ = lower u := by
  let f (x : ℝ) := 2*midMag u x-mag u x-lastMag u x
  have hf : Continuous f := by unfold f midMag lastMag mag; fun_prop
  have hz : midMag u 0 = lastMag u 0 := by simp [midMag,lastMag,mag]
  have he : midMag u (π/3) = mag u (π/3) := by
    unfold midMag mag
    rw [show π/3-turn= -(π/3) by dsimp [turn]; ring, cos_neg]
  have hp : 0 ≤ π/3 := by positivity
  obtain ⟨_,hz'⟩ := sector_order hu (show (0:ℝ) ∈ Set.Icc 0 (π/3) from ⟨le_rfl,hp⟩)
  obtain ⟨he',_⟩ := sector_order hu (show π/3 ∈ Set.Icc 0 (π/3) from ⟨hp,le_rfl⟩)
  have hmem : (0:ℝ) ∈ Set.Icc (f 0) (f (π/3)) := by
    constructor <;> unfold f <;> linarith
  obtain ⟨θ,ht,hθ⟩ := intermediate_value_Icc hp hf.continuousOn hmem
  exact ⟨θ,ht,(sector_lower_equality hu h1 ht).2.mpr (by unfold f at hθ; linarith)⟩

theorem forward_interval {u l : ℝ} (hu : 0 < u) (h1 : u < 1) :
    (∃ φ : ℝ, lvur u φ = l) ↔ lower u ≤ l ∧ l ≤ upper u := by
  have hm := upper_attained hu h1
  change lvur u (π/3)/u = upper u/u at hm
  have he := (div_left_inj₀ hu.ne').mp hm
  constructor
  · rintro ⟨φ,rfl⟩
    exact ⟨(div_le_div_iff_of_pos_right hu).mp (lower_bound hu h1 φ),
      (div_le_div_iff_of_pos_right hu).mp (upper_bound hu h1 φ)⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨θ,ht,hθ⟩ := lower_attained_sector hu h1
    obtain ⟨φ,_,hφ⟩ := intermediate_value_Icc ht.2 (continuous_lvur hu h1).continuousOn
      (show l ∈ Set.Icc (lvur u θ) (lvur u (π/3)) from ⟨hθ.symm ▸ hl,he.symm ▸ hr⟩)
    exact ⟨φ,hφ⟩
end VUFBounds
