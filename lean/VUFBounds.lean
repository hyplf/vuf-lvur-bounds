import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

noncomputable section

namespace VUFBounds

def mag (u θ : ℝ) := Real.sqrt (1 + u^2 + 2*u*Real.cos θ)

def mean3 (a b c : ℝ) := (a+b+c)/3

def lvur3 (a b c : ℝ) :=
  let m := mean3 a b c
  max (max (|a-m| / m) (|b-m| / m)) (|c-m| / m)

def lvur (u φ : ℝ) :=
  lvur3 (mag u φ) (mag u (φ-2*Real.pi/3)) (mag u (φ+2*Real.pi/3))

def s (u : ℝ) := Real.sqrt (1+u+u^2)
def upper (u : ℝ) := 2 * (s u - (1-u)) / (2*s u + (1-u))
def g (u : ℝ) := upper u / u

/-- Three times the Heron product divided by the squared quadratic sum. -/
def shape (a b c : ℝ) :=
  3*(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)/(a^2+b^2+c^2)^2

def topShape (l : ℝ) := ((1+2*l)*(1-l)^2) / (1+l^2/2)^2

private theorem top_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    topShape y < topShape x := by
  have hy0 : 0 < y := lt_of_le_of_lt hx hxy
  have hx1 : x < 1 := hxy.trans hy
  have hbr : 0 < 3*(x+y)-2*(x^2+x*y+y^2) := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1.le),
      mul_pos hy0 (sub_pos.mpr hy), mul_nonneg hx (sub_nonneg.mpr hy.le),
      mul_nonneg hy0.le (sub_nonneg.mpr hx1.le)]
  have hnum : (1+2*y)*(1-y)^2 < (1+2*x)*(1-x)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hxy) hbr]
  have hden : (1+x^2/2)^2 ≤ (1+y^2/2)^2 := by
    gcongr
  unfold topShape
  exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum (by positivity))
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)

theorem reduced_upper {d w : ℝ} (hd : 0 ≤ 1-2*d) :
    ((1-2*d)*((1+d)^2-w^2))/(1+d^2/2+w^2/6)^2 ≤ topShape |d| := by
  have hn : (1-2*d)*((1+d)^2-w^2) ≤ (1+2*|d|)*(1-|d|)^2 := by
    calc
      _ ≤ (1-2*d)*(1+d)^2 := by nlinarith [mul_nonneg hd (sq_nonneg w)]
      _ ≤ _ := by
        rcases le_total 0 d with h | h
        · rw [abs_of_nonneg h]
          nlinarith [mul_nonneg h (sq_nonneg d)]
        · rw [abs_of_nonpos h]
          ring_nf
          rfl
  have ha : (1+|d|^2/2)^2 ≤ (1+d^2/2+w^2/6)^2 := by
    rw [sq_abs]
    exact pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg w]) 2
  unfold topShape
  exact (div_le_div_of_nonneg_right hn (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ha)

private theorem normalized_shape {a b c : ℝ} (hm : mean3 a b c ≠ 0) :
    let m := mean3 a b c
    let d := (a-m)/m
    let w := (b-c)/m
    shape a b c = ((1-2*d)*((1+d)^2-w^2))/(1+d^2/2+w^2/6)^2 := by
  dsimp only
  let m := mean3 a b c
  let d := (a-m)/m
  let w := (b-c)/m
  change shape a b c = ((1-2*d)*((1+d)^2-w^2))/(1+d^2/2+w^2/6)^2
  have hd : d*m = a-m := div_mul_cancel₀ _ hm
  have hw : w*m = b-c := div_mul_cancel₀ _ hm
  have hsum : 3*m=a+b+c := by dsimp [m, mean3]; ring
  have ha : a = m*(1+d) := by linarith [mul_comm m d]
  have hb : b = m*(1-d/2+w/2) := by nlinarith only [hd, hw, hsum]
  have hc : c = m*(1-d/2-w/2) := by nlinarith only [hd, hw, hsum]
  unfold shape
  rw [ha,hb,hc]
  have hnorm : (m*(1+d))^2+(m*(1-d/2+w/2))^2+(m*(1-d/2-w/2))^2 =
      3*m^2*(1+d^2/2+w^2/6) := by ring
  rw [hnorm]
  have hpos : 0 < 1+d^2/2+w^2/6 := by positivity
  have hm' : m ≠ 0 := hm
  field_simp [hm']; ring

private theorem shape_to_dev {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < shape a b c) (ht : 0 ≤ t) (he : shape a b c = topShape t) :
    |a-mean3 a b c| / mean3 a b c ≤ t := by
  let m := mean3 a b c
  have hm : 0 < m := by dsimp [m,mean3]; positivity
  have htri : a < b+c := by
    by_contra! hn
    have hfac : 3*(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3*(a+b+c) by positivity)
        (show -a+b+c ≤ 0 by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h (by linarith)) (by linarith)
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hfac (sq_nonneg _))) hs
  let d := (a-m)/m
  have hdm : d*m = a-m := div_mul_cancel₀ _ hm.ne'
  have hs3 : 3*m=a+b+c := by dsimp [m,mean3]; ring
  have hhalf : d ≤ 1/2 := by
    change (a-m)/m ≤ _
    apply (div_le_iff₀ hm).mpr
    linarith
  have hd1 : |d| < 1 := by
    rw [abs_lt]
    exact ⟨(lt_div_iff₀ hm).mpr (by linarith), by linarith⟩
  have hu := reduced_upper (w := (b-c)/m) (d := d) (by linarith)
  rw [← normalized_shape hm.ne'] at hu
  change |a-m|/m ≤ t
  rw [← abs_of_pos hm, ← abs_div]
  rw [abs_of_pos hm]
  by_contra! hn
  exact (not_lt_of_ge (he ▸ hu)) (top_anti ht hn hd1)

private theorem mag_pos {u : ℝ} (hu : 0 < u) (h1 : u < 1) (θ : ℝ) :
    0 < mag u θ := by
  apply Real.sqrt_pos_of_pos
  nlinarith [mul_nonneg hu.le (show 0 ≤ Real.cos θ + 1 by linarith [Real.neg_one_le_cos θ]),
    sq_pos_of_pos (sub_pos.mpr h1)]

private theorem shape_from_squares {a b c A X Y : ℝ}
    (ha : a^2 = A+X) (hb : b^2 = A-X/2+Y/2) (hc : c^2 = A-X/2-Y/2) :
    shape a b c = 3*(3*A^2-3*X^2-Y^2)/(3*A)^2 := by
  have h : (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) =
      2*(a^2*b^2+b^2*c^2+c^2*a^2)-((a^2)^2+(b^2)^2+(c^2)^2) := by ring
  unfold shape
  rw [show 3*(a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) =
    3*((a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c)) by ring, h, ha, hb, hc]
  congr 1 <;> ring

private theorem shape_mags {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    shape (mag u φ) (mag u (φ-2*Real.pi/3)) (mag u (φ+2*Real.pi/3)) =
      3*(3*(1+u^2)^2-12*u^2)/(3*(1+u^2))^2 := by
  have hm (θ : ℝ) : (mag u θ)^2 = 1+u^2+2*u*Real.cos θ :=
    Real.sq_sqrt (Real.sqrt_pos.mp (mag_pos hu h1 θ)).le
  have hang : 2*Real.pi/3 = Real.pi - Real.pi/3 := by ring
  have hcos : Real.cos (2*Real.pi/3) = -(1/2 : ℝ) := by
    rw [hang, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [hang, Real.sin_pi_sub, Real.sin_pi_div_three]
  let X := 2*u*Real.cos φ
  let Y := 2*u*Real.sqrt 3*Real.sin φ
  have hb : (mag u (φ-2*Real.pi/3))^2 = (1+u^2)-X/2+Y/2 := by
    rw [hm, Real.cos_sub, hcos, hsin]; dsimp [X,Y]; ring
  have hc : (mag u (φ+2*Real.pi/3))^2 = (1+u^2)-X/2-Y/2 := by
    rw [hm, Real.cos_add, hcos, hsin]; dsimp [X,Y]; ring
  rw [shape_from_squares (hm φ) hb hc]
  have hcircle : 3*X^2+Y^2 = 12*u^2 := by
    dsimp [X,Y]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination 12*u^2 * Real.sin_sq_add_cos_sq φ
  congr 1
  linarith

private theorem shape_endpoint {u : ℝ} (hu : 0 < u) :
    shape (1-u) (s u) (s u) = 3*(3*(1+u^2)^2-12*u^2)/(3*(1+u^2))^2 := by
  have hs : (s u)^2 = 1+u+u^2 := Real.sq_sqrt (by positivity)
  rw [shape_from_squares (A:=1+u^2) (X:=-2*u) (Y:=0) (by ring)
    (by rw [hs]; ring) (by rw [hs]; ring)]
  ring

private theorem endpoint_normal {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    0 ≤ upper u ∧ shape (1-u) (s u) (s u) = topShape (upper u) := by
  have hs0 : 0 < s u := Real.sqrt_pos_of_pos (by positivity)
  have hs : (s u)^2 = 1+u+u^2 := Real.sq_sqrt (by positivity)
  have hsu : 1-u < s u := by nlinarith [sq_nonneg u]
  have ht : 0 ≤ upper u := div_nonneg (by linarith) (by linarith)
  have hm : 0 < mean3 (1-u) (s u) (s u) := by unfold mean3; linarith
  have hd : ((1-u)-mean3 (1-u) (s u) (s u))/mean3 (1-u) (s u) (s u) = -upper u := by
    unfold mean3 upper
    have h : 2*s u+(1-u) ≠ 0 := by linarith
    have hh : 1-u+s u+s u ≠ 0 := by linarith
    field_simp; ring
  refine ⟨ht, ?_⟩
  rw [normalized_shape hm.ne', hd]
  simp [topShape,sub_eq_add_neg]

private theorem lvur3_bound {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 < shape a b c) (ht : 0 ≤ t) (he : shape a b c = topShape t) :
    lvur3 a b c ≤ t := by
  have hab : shape b a c = shape a b c := by unfold shape; ring
  have hac : shape c b a = shape a b c := by unfold shape; ring
  have ma : mean3 b a c = mean3 a b c := by unfold mean3; ring
  have mc : mean3 c b a = mean3 a b c := by unfold mean3; ring
  have ba := shape_to_dev ha hb hc hp ht he
  have bb := shape_to_dev hb ha hc (hab.symm ▸ hp) ht (hab.trans he)
  have bc := shape_to_dev hc hb ha (hac.symm ▸ hp) ht (hac.trans he)
  rw [ma] at bb
  rw [mc] at bc
  exact max_le (max_le ba bb) bc

theorem upper_bound {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lvur u φ / u ≤ g u := by
  obtain ⟨ht, he⟩ := endpoint_normal hu h1
  have hshape := shape_mags hu h1 φ
  have hpos : 0 < 3*(3*(1+u^2)^2-12*u^2)/(3*(1+u^2))^2 := by
    have hid : 3*(1+u^2)^2-12*u^2 = 3*((1-u)*(1+u))^2 := by ring
    rw [hid]
    have : 0 < 1-u := by linarith
    positivity
  apply div_le_div_of_nonneg_right _ hu.le
  apply lvur3_bound (mag_pos hu h1 φ) (mag_pos hu h1 (φ-2*Real.pi/3))
    (mag_pos hu h1 (φ+2*Real.pi/3)) (hshape.symm ▸ hpos) ht
  exact hshape.trans ((shape_endpoint hu).symm.trans he)

theorem upper_attained {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    lvur u (Real.pi/3) / u = g u := by
  apply le_antisymm (upper_bound hu h1 _)
  apply div_le_div_of_nonneg_right _ hu.le
  have hs : 0 < s u := Real.sqrt_pos_of_pos (by positivity)
  have hsq : (s u)^2 = 1+u+u^2 := Real.sq_sqrt (by positivity)
  have hsu : 1-u < s u := by nlinarith [sq_nonneg u]
  have hmag (θ : ℝ) (h : Real.cos θ = 1/2) : mag u θ = s u := by
    unfold mag s
    rw [h]
    congr 1
    ring
  have hb : Real.cos (Real.pi/3-2*Real.pi/3) = 1/2 := by
    rw [show Real.pi/3-2*Real.pi/3 = -(Real.pi/3) by ring, Real.cos_neg, Real.cos_pi_div_three]
  have hc : mag u (Real.pi/3+2*Real.pi/3) = 1-u := by
    unfold mag
    rw [show Real.pi/3+2*Real.pi/3 = Real.pi by ring, Real.cos_pi,
      show 1+u^2+2*u*(-1)=(1-u)^2 by ring, Real.sqrt_sq (by linarith)]
  unfold lvur
  rw [hmag _ Real.cos_pi_div_three, hmag _ hb, hc]
  apply le_trans _ (le_max_right _ _)
  change upper u ≤ |1-u-mean3 (s u) (s u) (1-u)| / mean3 (s u) (s u) (1-u)
  unfold upper mean3
  rw [abs_of_nonpos (by linarith : 1-u-(s u+s u+(1-u))/3 ≤ 0)]
  apply le_of_eq
  have h : 2*s u+(1-u) ≠ 0 := by linarith
  have hh : s u+s u+(1-u) ≠ 0 := by linarith
  field_simp
  ring

end VUFBounds

namespace VUFBounds

def hRatio (u : ℝ) := (1-u^2)/(1+u^2)

theorem magnitude_pos {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    0 < mag u φ := mag_pos hu h1 φ

theorem magnitude_sq {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    (mag u φ)^2 = 1+u^2+2*u*Real.cos φ :=
  Real.sq_sqrt (Real.sqrt_pos.mp (mag_pos hu h1 φ)).le

theorem magnitude_invariant {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    shape (mag u φ) (mag u (φ-2*Real.pi/3)) (mag u (φ+2*Real.pi/3)) = (hRatio u)^2 := by
  rw [shape_mags hu h1]
  unfold hRatio
  field_simp
  ring

theorem upper_invariant {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    topShape (upper u) = (hRatio u)^2 := by
  rw [← (endpoint_normal hu h1).2, shape_endpoint hu]
  unfold hRatio
  field_simp
  ring

theorem topShape_strictAnti {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    topShape y < topShape x := top_anti hx hxy hy

def reducedShape (d w : ℝ) := ((1-2*d)*((1+d)^2-w^2))/(1+d^2/2+w^2/6)^2

theorem normalized_invariant {a b c : ℝ} (hm : mean3 a b c ≠ 0) :
    shape a b c = reducedShape ((a-mean3 a b c)/mean3 a b c) ((b-c)/mean3 a b c) :=
  normalized_shape hm

end VUFBounds
