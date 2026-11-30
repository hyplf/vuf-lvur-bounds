import VUFBounds.Phasors
noncomputable section
namespace VUFBounds
open Real

theorem heron_beta (x y z : ℝ) (hs : x^2+y^2+z^2 ≠ 0) :
    shape x y z = 3-6*((x^4+y^4+z^4)/(x^2+y^2+z^2)^2) := by
  unfold shape
  field_simp
  ring

theorem from_magnitudes {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    fromH (sqrt (shape (mag u φ) (midMag u φ) (lastMag u φ))) = u := by
  have hh := hRatio_mem hu h1
  change fromH (sqrt (shape (mag u φ) (mag u (φ-turn)) (mag u (φ+turn)))) = u
  rw [magnitude_invariant hu h1,sqrt_sq hh.1.le]
  exact le_antisymm ((inverse_order hh.1 hh.2 hu).1.mpr le_rfl)
    ((inverse_order hh.1 hh.2 hu).2.mpr le_rfl)

private theorem equal_scale_shape (x y z t : ℝ) (ht : t ≠ 0) :
    shape (t*x) (t*y) (t*z)=shape x y z := by
  unfold shape
  rw [show (t*x)^2+(t*y)^2+(t*z)^2=t^2*(x^2+y^2+z^2) by ring]
  rw [show 3*(t*x+t*y+t*z)*(-(t*x)+t*y+t*z)*(t*x-t*y+t*z)*(t*x+t*y-t*z) =
    t^4*(3*(x+y+z)*(-x+y+z)*(x-y+z)*(x+y-z)) by ring, mul_pow,
    show (t^2)^2=t^4 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ht)

private theorem reconstruct {u a b c : ℝ} (hu : 0 < u) (h1 : u < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hS : a^2+b^2+c^2=3*(1+u^2)) (he : shape a b c=(hRatio u)^2) :
    ∃ φ, mag u φ=a ∧ midMag u φ=b ∧ lastMag u φ=c := by
  let A := 1+u^2
  let X := a^2-A
  let Y := b^2-c^2
  have hA : 0 < A := by dsimp [A]; positivity
  change a^2+b^2+c^2=3*A at hS
  have hβ := heron_beta a b c (show a^2+b^2+c^2 ≠ 0 by linarith)
  rw [he,hS] at hβ
  unfold hRatio at hβ
  change ((1-u^2)/A)^2 = _ at hβ
  field_simp at hβ
  have hab : a^2=A+X := by dsimp [X]; ring
  have hbb : b^2=A-X/2+Y/2 := by dsimp [X,Y]; linarith
  have hcb : c^2=A-X/2-Y/2 := by dsimp [X,Y]; linarith
  simp only [show a^4=(a^2)^2 by ring,show b^4=(b^2)^2 by ring,show c^4=(c^2)^2 by ring,
    hab,hbb,hcb] at hβ
  have hcircle : 3*X^2+Y^2=12*u^2 := by
    dsimp only [A] at hβ
    linear_combination hβ/3
  let z : ℂ := ⟨X/(2*u),Y/(2*u*sqrt 3)⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm,Complex.normSq_apply]
    change X/(2*u)*(X/(2*u))+Y/(2*u*sqrt 3)*(Y/(2*u*sqrt 3))=1^2
    field_simp
    rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith
  have hz' : z ≠ 0 := by intro hh; simp [hh] at hz
  have hcos : cos z.arg=X/(2*u) := by rw [Complex.cos_arg hz',hz,div_one]
  have hsin : sin z.arg=Y/(2*u*sqrt 3) := by rw [Complex.sin_arg,hz,div_one]
  refine ⟨z.arg,?_,?_,?_⟩
  · apply (sq_eq_sq₀ (magnitude_pos hu h1 _).le ha).mp
    rw [magnitude_sq hu h1,hcos,hab]
    dsimp only [A]
    field_simp
  · apply (sq_eq_sq₀ (magnitude_pos hu h1 _).le hb).mp
    rw [magnitude_sq hu h1,mid_cos,hcos,hsin,hbb]
    dsimp only [A]
    field_simp
    ring
  · apply (sq_eq_sq₀ (magnitude_pos hu h1 _).le hc).mp
    rw [magnitude_sq hu h1,last_cos,hcos,hsin,hcb]
    dsimp only [A]
    field_simp
    ring

/-- Every strict non-equilateral triangle is realized by a positive scale and a raw angle. -/
theorem triangle_realization {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx' : x < y+z) (hy' : y < x+z) (hz' : z < x+y) (hne : ¬ (x=y ∧ y=z)) :
    let u := fromH (sqrt (shape x y z))
    0 < u ∧ u < 1 ∧ ∃ t > 0, ∃ φ, mag u φ=t*x ∧ midMag u φ=t*y ∧ lastMag u φ=t*z := by
  let S := x^2+y^2+z^2
  have hS : 0 < S := by dsimp [S]; positivity
  have he : 0 < shape x y z :=
    div_pos (mul_pos (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)) (by linarith))
      (sq_pos_of_pos hS)
  have hdiff : 0 < (x^2-y^2)^2+(y^2-z^2)^2+(z^2-x^2)^2 := by
    by_contra! hn
    apply hne
    constructor
    · apply (sq_eq_sq₀ hx.le hy.le).mp
      nlinarith [sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2),sq_nonneg (x^2-y^2)]
    · apply (sq_eq_sq₀ hy.le hz.le).mp
      nlinarith [sq_nonneg (y^2-z^2),sq_nonneg (z^2-x^2),sq_nonneg (x^2-y^2)]
  have hsmall : shape x y z < 1 := by
    apply (div_lt_one (sq_pos_of_pos hS)).mpr
    dsimp only [S]
    nlinarith only [hdiff]
  let h := sqrt (shape x y z)
  have hh : 0 < h := sqrt_pos_of_pos he
  have hs : h^2=shape x y z := sq_sqrt he.le
  have hh₁ : h < 1 := by nlinarith
  let u := fromH h
  obtain ⟨hu,h1,_⟩ := fromH_spec hh hh₁
  have hi := inverse_order hh hh₁ hu
  have heq : hRatio u=h := le_antisymm (hi.1.mp le_rfl) (hi.2.mp le_rfl)
  let t := sqrt (3*(1+u^2)/S)
  have ht : 0 < t := sqrt_pos_of_pos (by positivity)
  have htS : t^2*S=3*(1+u^2) := by rw [show t^2=_ from sq_sqrt (show 0 ≤ 3*(1+u^2)/S by positivity),
    div_mul_cancel₀ _ hS.ne']
  have hsum : (t*x)^2+(t*y)^2+(t*z)^2=3*(1+u^2) := by
    dsimp only [S] at htS
    linear_combination htS
  have hshape : shape (t*x) (t*y) (t*z)=(hRatio u)^2 := by rw [equal_scale_shape _ _ _ _ ht.ne',heq,hs]
  exact ⟨hu,h1,t,ht,reconstruct hu h1 (by positivity) (by positivity) (by positivity) hsum hshape⟩
end VUFBounds

namespace VUFBounds
theorem equilateral_case {x : ℝ} (hx : 0 < x) (φ : ℝ) :
    fromH (Real.sqrt (shape x x x))=0 ∧
    x*mag 0 φ=x ∧ x*midMag 0 φ=x ∧ x*lastMag 0 φ=x := by
  have hs : shape x x x=1 := by
    unfold shape
    field_simp
    ring
  simp [hs,fromH,midMag,lastMag,mag]
end VUFBounds

namespace VUFBounds
open Real ComplexConjugate

/-- Unsigned area, using the planar determinant of the first two line phasors. -/
def lineArea (q : ℂ) := |(conj (lineA q)*lineB q).im|/2

theorem phasor_area_invariant {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    16*(lineArea (negSeq u φ))^2=3*(1-u^2)^2 ∧
    4*sqrt 3*lineArea (negSeq u φ)/((mag u φ)^2+(midMag u φ)^2+(lastMag u φ)^2)=hRatio u := by
  have hcross (q : ℂ) : (conj (lineA q)*lineB q).im= -(sqrt 3/2)*(1-‖q‖^2) := by
    simp only [lineA,lineB,omega,omegaBar,Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,
      Complex.conj_im,Complex.conj_re,Complex.one_re,Complex.one_im,Complex.sq_norm,Complex.normSq_apply]
    ring
  have hpos : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+u by positivity)]
  have ha : lineArea (negSeq u φ)=sqrt 3*(1-u^2)/4 := by
    unfold lineArea
    rw [hcross,negSeq_norm hu.le,abs_of_nonpos (by nlinarith [mul_nonneg (sqrt_nonneg (3:ℝ)) hpos.le])]
    ring
  rw [ha,sum_magnitude_sq hu h1]
  have hs := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · linear_combination (1-u^2)^2*hs
  · unfold hRatio
    field_simp
    linear_combination hs
end VUFBounds
