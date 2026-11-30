import VUFBounds.Certificates
noncomputable section
namespace VUFBounds
open Real Filter Topology

private def lowerDen (u : ℝ) :=
  let h := hRatio u
  let b := 4+4*h^2/3
  b+sqrt (b^2+4*(4*h^2/9)*(1-h^2))
private def lowerFactor (u : ℝ) := sqrt (8/((1+u^2)^2*lowerDen u))

private theorem lowerDen_pos (u : ℝ) : 0 < lowerDen u := by unfold lowerDen; dsimp; positivity
private theorem factor_continuous : Continuous lowerFactor := by
  have hh : Continuous hRatio := by unfold hRatio; fun_prop (disch := intros; positivity)
  have hd : Continuous lowerDen := by unfold lowerDen; dsimp only; fun_prop
  unfold lowerFactor
  fun_prop (disch := intro x; have := lowerDen_pos x; positivity)

private theorem lower_factor {u : ℝ} (hu : 0 < u) : lower u=u*lowerFactor u := by
  have hid : 1-(hRatio u)^2=4*u^2/(1+u^2)^2 := by unfold hRatio; field_simp; ring
  change sqrt (2*(1-(hRatio u)^2)/lowerDen u)=u*sqrt (8/((1+u^2)^2*lowerDen u))
  rw [hid,show 2*(4*u^2/(1+u^2)^2)/lowerDen u = u^2*(8/((1+u^2)^2*lowerDen u)) by
    field_simp [(lowerDen_pos u).ne']
    ring, sqrt_mul (sq_nonneg u),sqrt_sq hu.le]

private theorem factor_zero : lowerFactor 0=sqrt 3/2 := by
  have he : lowerDen 0=32/3 := by
    norm_num [lowerDen,hRatio]
  unfold lowerFactor
  rw [he]
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [sq_sqrt (by norm_num),div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

private theorem factor_one : lowerFactor 1=1/2 := by
  unfold lowerFactor lowerDen hRatio
  norm_num

theorem lower_gain_at_balance :
    Tendsto (fun u => lower u/u) (𝓝[>] (0:ℝ)) (𝓝 (sqrt 3/2)) := by
  rw [← factor_zero]
  apply factor_continuous.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with u hu
  change 0 < u at hu
  rw [lower_factor hu,mul_div_cancel_left₀ _ hu.ne']

theorem lower_gain_at_one :
    Tendsto (fun u => lower u/u) (𝓝[<] (1:ℝ)) (𝓝 (1/2:ℝ)) := by
  rw [← factor_one]
  apply factor_continuous.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu
  change 0 < u at hu
  rw [lower_factor hu,mul_div_cancel_left₀ _ hu.ne']

theorem min_angle_at_balance : Tendsto minAngle (𝓝[>] (0:ℝ)) (𝓝 (π/6)) := by
  let f (u : ℝ) := turn-arccos (-(1+u^2)*u*(lowerFactor u)^2/(3+2*(u*lowerFactor u)^2))
  have hc := factor_continuous
  have hf : Continuous f := by unfold f; fun_prop (disch := intros; positivity)
  have hzero : f 0=π/6 := by simp [f,arccos_zero,turn]; ring
  rw [← hzero]
  apply hf.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with u hu
  change 0 < u at hu
  unfold f minAngle
  rw [lower_factor hu]
  congr 2
  field_simp
end VUFBounds
