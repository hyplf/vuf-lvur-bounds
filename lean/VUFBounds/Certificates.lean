import VUFBounds.Angles
import VUFBounds.Multiplier
noncomputable section
namespace VUFBounds
open Real Filter Topology

private theorem from_fraction {p q n : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hn : 0 ≤ n) (he : q^2-p^2=n^2) :
    fromH (p/q) = n/(q+p) := by
  have hqp : 0 < q+p := by linarith
  have hr : (1-p/q)/(1+p/q)=(n/(q+p))^2 := by
    have h : 1+p/q=(q+p)/q := by field_simp
    rw [h]
    field_simp
    linear_combination he
  unfold fromH
  rw [hr,sqrt_sq (div_nonneg hn hqp.le)]

theorem inverse_stable_min {l : ℝ} (hl : 0 < l) (h1 : l < 1) :
    uMinus l = l*(2-l/2)/(1+l^2/2+(1-l)*sqrt (1+2*l)) := by
  have hs := sq_sqrt (show 0 ≤ 1+2*l by positivity)
  apply from_fraction (mul_nonneg (sub_nonneg.mpr h1.le) (sqrt_nonneg _)) (by positivity)
    (mul_nonneg hl.le (by linarith))
  rw [mul_pow (1-l),hs]
  ring

theorem inverse_stable_max {l : ℝ} (hl : 0 < l) (hh : l < 1/2) :
    uPlus l = l*sqrt (16/3+4*l^2/9)/(1+2*l^2/3+sqrt (1-4*l^2)) := by
  have hr : 0 < 1-4*l^2 := by nlinarith [mul_pos (show 0 < 1-2*l by linarith) (show 0 < 1+2*l by positivity)]
  apply from_fraction (sqrt_nonneg _) (by positivity) (mul_nonneg hl.le (sqrt_nonneg _))
  rw [sq_sqrt hr.le,mul_pow,sq_sqrt (by positivity)]
  ring

theorem lower_certificate {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    sqrt 3/2*u/(1+u^2) ≤ lower u := by
  let l := lower u
  let h := hRatio u
  obtain ⟨hl,hr⟩ := lower_root hu h1
  change h^2*(1+2*l^2/3)^2+4*l^2-1=0 at hr
  have hz : (1-h^2)*(1+2*l^2/3)^2=16*l^2/3+4*l^4/9 := by linear_combination -hr
  have hb : 1-h^2 ≤ 16*l^2/3 := by
    apply (mul_le_mul_iff_left₀ (show 0 < (1+2*l^2/3)^2 by positivity)).mp
    rw [hz]
    nlinarith [show 0 ≤ l^4 by positivity,show 0 ≤ l^6 by positivity]
  have hi : 1-h^2=4*u^2/(1+u^2)^2 := by unfold h hRatio; field_simp; ring
  rw [hi] at hb
  apply (sq_le_sq₀ (by positivity) hl.le).mp
  rw [div_pow,mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  change _ ≤ l^2
  rw [div_le_iff₀ (by positivity)] at hb ⊢
  linarith

private theorem h_strictAnti {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : hRatio y < hRatio x := by
  unfold hRatio
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < x+y by linarith)]

theorem lower_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) : lower x < lower y := by
  obtain ⟨hlx,hₓ⟩ := lower_root hx (hxy.trans hy)
  obtain ⟨hly,hᵧ⟩ := lower_root (hx.trans hxy) hy
  have hh := h_strictAnti hx.le hxy
  have hs := (sq_lt_sq₀ (hRatio_mem (hx.trans hxy) hy).1.le (hRatio_mem hx (hxy.trans hy)).1.le).mpr hh
  have hneg : residual (hRatio y) (lower x) < 0 := by
    unfold residual at hₓ ⊢
    linarith [mul_lt_mul_of_pos_right hs (show 0 < (1+2*(lower x)^2/3)^2 by positivity)]
  by_contra! hn
  rcases hn.eq_or_lt with h|h
  · rw [← h,hᵧ] at hneg
    linarith
  · linarith [residual_strictMono (h:=hRatio y) hly.le h]

theorem uPlus_lower {u : ℝ} (hu : 0 < u) (hh : u < 1) : uPlus (lower u)=u := by
  obtain ⟨hp,hr⟩ := lower_root hu hh
  have hl := lower_lt_half hu hh
  obtain ⟨hlo,hhi,h₀⟩ := lowH_spec hp hl
  have hd : 0 < (1+2*(lower u)^2/3)^2 := by positivity
  have he : lowH (lower u) = hRatio u := by
    apply (sq_eq_sq₀ hlo.le (hRatio_mem hu hh).1.le).mp
    apply (mul_right_cancel₀ hd.ne')
    unfold residual at hr h₀
    linarith
  have hi := inverse_order hlo (hhi.trans (highH_spec hp (by linarith)).2.1) hu
  exact le_antisymm (hi.1.mpr he.ge) (hi.2.mpr he.le)

theorem upper_certificate {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    upper u ≤ u * (1 + u / 4) := by
  unfold upper
  have hs : 0 < s u := Real.sqrt_pos.2 (by positivity)
  have hsq : (s u)^2 = 1 + u + u^2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 2 * s u + (1 - u) := by linarith
  rw [div_le_iff₀ hden]
  have hrhs : 0 < (1 - u) * (2 + u + u^2 / 4) := by
    have : 0 < 1 - u := by linarith
    positivity
  by_cases hsign : 2 - 2 * u - u^2 / 2 ≤ 0
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hsign hs.le]
  · have hsign : 0 < 2 - 2 * u - u^2 / 2 := lt_of_not_ge hsign
    have hu85 : u < 17 / 20 := by
      by_contra! h
      nlinarith
    have hpoly : 0 < 24 - 17 * u - 10 * u^2 - u^3 := by
      have hu2 : u^2 < (17 / 20 : ℝ)^2 := by nlinarith
      have hu3 : u^3 < (17 / 20 : ℝ)^3 := by nlinarith
      nlinarith
    have hdiff : ((1 - u) * (2 + u + u^2 / 4))^2 - ((2 - 2 * u - u^2 / 2) * s u)^2 =
        3 * u^3 * (24 - 17 * u - 10 * u^2 - u^3) / 16 := by
      rw [mul_pow, mul_pow, hsq]; ring
    have hgt : ((2 - 2 * u - u^2 / 2) * s u)^2 < ((1 - u) * (2 + u + u^2 / 4))^2 := by
      have : 0 < 3 * u^3 * (24 - 17 * u - 10 * u^2 - u^3) / 16 := by positivity
      linarith
    have hlin : (2 - 2 * u - u^2 / 2) * s u ≤ (1 - u) * (2 + u + u^2 / 4) := by
      nlinarith [mul_pos hsign hs]
    linarith

theorem uPlus_over_L_strictMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1/2) :
    uPlus x/x < uPlus y/y := by
  have hy₀ := hx.trans hxy
  have hsq : x^2 < y^2 := (sq_lt_sq₀ hx.le hy₀.le).mpr hxy
  have hr : 0 < 1-4*y^2 := by nlinarith [mul_pos (show 0 < 1-2*y by linarith) (show 0 < 1+2*y by positivity)]
  have hx' := sq_sqrt (show 0 ≤ 1-4*x^2 by linarith)
  have hy' := sq_sqrt hr.le
  let sx := sqrt (1-4*x^2)
  let sy := sqrt (1-4*y^2)
  have hdif : sy < sx := sqrt_lt_sqrt hr.le (by linarith)
  have hsum : sx+sy ≤ 2 := by
    change sx^2=1-4*x^2 at hx'
    change sy^2=1-4*y^2 at hy'
    nlinarith [sq_nonneg (sx-1),sq_nonneg (sy-1),sq_nonneg x,sq_nonneg y]
  have hdec : 1+2*y^2/3+sy < 1+2*x^2/3+sx := by
    have hd : (sx-sy)*(sx+sy)=4*(y^2-x^2) := by dsimp [sx,sy]; nlinarith only [hx',hy']
    nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hdif.le)]
  have hpos : 0 < 1+2*y^2/3+sy := by dsimp [sy]; positivity
  have hn : sqrt (16/3+4*x^2/9) < sqrt (16/3+4*y^2/9) := sqrt_lt_sqrt (by positivity) (by linarith)
  have hrepr (z : ℝ) (hz : 0 < z) (hz1 : z < 1/2) :
      uPlus z/z=sqrt (16/3+4*z^2/9)/(1+2*z^2/3+sqrt (1-4*z^2)) := by
    rw [inverse_stable_max hz hz1]; field_simp
  rw [hrepr _ hx (hxy.trans hy),hrepr _ hy₀ hy]
  exact (div_le_div_of_nonneg_left (sqrt_nonneg _) hpos hdec.le).trans_lt (div_lt_div_of_pos_right hn hpos)

theorem lower_gain_decreases {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    lower y/y < lower x/x := by
  have h := uPlus_over_L_strictMono (lower_root hx (hxy.trans hy)).1 (lower_strictMono hx hxy hy)
    (lower_lt_half (hx.trans hxy) hy)
  rw [uPlus_lower hx (hxy.trans hy),uPlus_lower (hx.trans hxy) hy,
    div_lt_div_iff₀ (lower_root hx (hxy.trans hy)).1 (lower_root (hx.trans hxy) hy).1] at h
  rw [div_lt_div_iff₀ (hx.trans hxy) hx]
  linarith
end VUFBounds
