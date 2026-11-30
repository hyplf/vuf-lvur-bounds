import VUFBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace VUFBounds
open Real

abbrev turn : ℝ := 2 * π / 3
def midMag (u φ : ℝ) := mag u (φ-turn)
def lastMag (u φ : ℝ) := mag u (φ+turn)

theorem hRatio_mem {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    0 < hRatio u ∧ hRatio u < 1 := by
  have hh : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0 < 1+u by positivity)]
  exact ⟨div_pos hh (by positivity), (div_lt_one (by positivity)).mpr (by nlinarith [sq_pos_of_pos hu])⟩

theorem lvur_even (u φ : ℝ) : lvur u (-φ) = lvur u φ := by
  have h (x : ℝ) : mag u (-x) = mag u x := by simp [mag]
  unfold lvur
  rw [show -φ-turn = -(φ+turn) by ring, show -φ+turn = -(φ-turn) by ring, h, h, h]
  simp only [lvur3, mean3, add_right_comm (mag u φ) (mag u (φ+turn)) (mag u (φ-turn))]
  simp only [max_left_comm, max_comm]

theorem lvur_periodic (u : ℝ) : Function.Periodic (lvur u) turn := by
  intro x
  have h : mag u (x+turn+turn) = mag u (x-turn) := by
    unfold mag
    rw [show x+turn+turn = x-turn+2*π by dsimp [turn]; ring, cos_add_two_pi]
  unfold lvur
  rw [show x+turn-turn=x by ring, h]
  unfold lvur3 mean3
  rw [show mag u (x+turn)+mag u x+mag u (x-turn) =
    mag u x+mag u (x-turn)+mag u (x+turn) by ring]
  simp only [max_left_comm, max_comm]

/-- Reflection and integral period shifts reduce every angle to the closed sector. -/
theorem sector_representative (φ : ℝ) : ∃ θ : ℝ, ∃ k : ℤ,
    θ ∈ Set.Icc 0 (π/3) ∧ (φ = θ+k*turn ∨ φ = -θ+k*turn) := by
  obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0 < turn by dsimp [turn]; positivity)
    φ (-(π/3))
  rw [zsmul_eq_mul] at hk
  obtain ⟨hl,hr⟩ := hk
  by_cases hp : 0 ≤ φ-k*turn
  · exact ⟨_,k,⟨hp,by dsimp [turn] at *; linarith⟩,Or.inl (by ring)⟩
  · exact ⟨-(φ-k*turn),k,⟨by linarith,by linarith⟩,Or.inr (by ring)⟩

theorem lvur_of_representative {φ θ : ℝ} (u : ℝ) (k : ℤ)
    (hk : φ = θ+k*turn ∨ φ = -θ+k*turn) : lvur u φ = lvur u θ := by
  have h := (lvur_periodic u).int_mul k
  rcases hk with h₁ | h₂
  · exact h₁ ▸ h θ
  · rw [h₂, h (-θ), lvur_even]

theorem sector_order {u θ : ℝ} (hu : 0 < u) (ht : θ ∈ Set.Icc 0 (π/3)) :
    lastMag u θ ≤ midMag u θ ∧ midMag u θ ≤ mag u θ := by
  obtain ⟨hl,hr⟩ := ht
  have hmid : cos (θ-turn) = cos (turn-θ) := by rw [← cos_neg]; congr 1; ring
  have h₁ : cos (θ+turn) ≤ cos (turn-θ) := cos_le_cos_of_nonneg_of_le_pi
    (by dsimp [turn]; linarith [pi_pos]) (by dsimp [turn]; linarith) (by linarith)
  have h₂ : cos (turn-θ) ≤ cos θ := cos_le_cos_of_nonneg_of_le_pi hl
    (by dsimp [turn]; linarith [pi_pos]) (by dsimp [turn]; linarith)
  unfold midMag lastMag mag
  rw [hmid]
  constructor <;> apply Real.sqrt_le_sqrt <;> gcongr

theorem mid_cos (θ : ℝ) : cos (θ-turn) = -cos θ/2 + sqrt 3*sin θ/2 := by
  rw [cos_sub, show turn=π-π/3 by dsimp [turn]; ring, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]
  ring

theorem last_cos (θ : ℝ) : cos (θ+turn) = -cos θ/2 - sqrt 3*sin θ/2 := by
  rw [cos_add, show turn=π-π/3 by dsimp [turn]; ring, cos_pi_sub, sin_pi_sub,
    cos_pi_div_three, sin_pi_div_three]
  ring

theorem sum_magnitude_sq {u : ℝ} (hu : 0 < u) (h1 : u < 1) (θ : ℝ) :
    (mag u θ)^2+(midMag u θ)^2+(lastMag u θ)^2 = 3*(1+u^2) := by
  unfold midMag lastMag
  simp only [magnitude_sq hu h1, mid_cos, last_cos]
  ring

theorem continuous_lvur {u : ℝ} (hu : 0 < u) (h1 : u < 1) : Continuous (lvur u) := by
  have hm (x : ℝ) : mean3 (mag u x) (midMag u x) (lastMag u x) ≠ 0 := by
    have := magnitude_pos hu h1 x
    have := magnitude_pos hu h1 (x-turn)
    have := magnitude_pos hu h1 (x+turn)
    unfold mean3 midMag lastMag
    positivity
  unfold lvur lvur3 mean3 mag
  dsimp only
  fun_prop (disch := intros; apply hm)
end VUFBounds
