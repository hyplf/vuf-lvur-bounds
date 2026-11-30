import VUFBounds.Angles
noncomputable section
namespace VUFBounds
open Real

/-- At least one of the three entries is the mean of the other two. -/
def InProgression (a b c : ℝ) : Prop := 2*a=b+c ∨ 2*b=a+c ∨ 2*c=a+b
private def gap (u x : ℝ) :=
  let a := mag u x
  let b := midMag u x
  let c := lastMag u x
  (2*a-b-c)*(2*b-a-c)*(2*c-a-b)

private theorem gap_zero (u x : ℝ) : gap u x=0 ↔ InProgression (mag u x) (midMag u x) (lastMag u x) := by
  simp only [gap,InProgression,mul_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (h|h|h)
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

theorem lower_iff_progression {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) :
    lvur u φ=lower u ↔ InProgression (mag u φ) (midMag u φ) (lastMag u φ) := by
  have heven (x : ℝ) : gap u (-x)=gap u x := by
    have h (t : ℝ) : mag u (-t)=mag u t := by simp [mag]
    unfold gap midMag lastMag
    dsimp only
    rw [show -x-turn= -(x+turn) by ring,show -x+turn= -(x-turn) by ring,h,h,h]
    ring
  have hperiod : Function.Periodic (gap u) turn := by
    intro x
    have hc : mag u (x+turn+turn)=mag u (x-turn) := by
      unfold mag; rw [show x+turn+turn=x-turn+2*π by dsimp [turn]; ring,cos_add_two_pi]
    unfold gap midMag lastMag
    dsimp only
    rw [show x+turn-turn=x by ring,hc]
    ring
  obtain ⟨θ,k,ht,hk⟩ := sector_representative φ
  have hgap : gap u φ=gap u θ := by
    rcases hk with ha|ha
    · rw [ha,hperiod.int_mul k θ]
    · rw [ha,hperiod.int_mul k (-θ),heven]
  rw [← gap_zero,hgap,gap_zero,lvur_of_representative u k hk,(sector_lower_equality hu h1 ht).2]
  obtain ⟨hcb,hba⟩ := sector_order hu ht
  constructor
  · exact fun h => Or.inr (Or.inl h)
  · rintro (h|h|h) <;> linarith

theorem reduced_strictAnti {d w₁ w₂ : ℝ} (hd : 0 < 1-2*d) (hw : 0 ≤ w₁) (hw' : w₁ < w₂)
    (hn : 0 ≤ (1+d)^2-w₂^2) : reducedShape d w₂ < reducedShape d w₁ := by
  have hs := (sq_lt_sq₀ hw (hw.trans hw'.le)).mpr hw'
  have hnum := mul_lt_mul_of_pos_left (show (1+d)^2-w₂^2 < (1+d)^2-w₁^2 by linarith) hd
  have hden : (1+d^2/2+w₁^2/6)^2 ≤ (1+d^2/2+w₂^2/6)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact (div_le_div_of_nonneg_left (mul_nonneg hd.le hn) (by positivity) hden).trans_lt
    (div_lt_div_of_pos_right hnum (by positivity))

theorem negative_family {l w : ℝ} (hl : 0 < l) (h1 : l < 1) (hw : 0 ≤ w) (hwl : w ≤ l) :
    let a := 1-l
    let b := 1+l/2+w/2
    let c := 1+l/2-w/2
    lvur3 a b c=l ∧ shape a b c=reducedShape (-l) w ∧
      ((a < b+c ∧ b < a+c ∧ c < a+b) ↔ w < 1-l) := by
  dsimp only
  have hm : mean3 (1-l) (1+l/2+w/2) (1+l/2-w/2)=1 := by unfold mean3; ring
  refine ⟨?_,?_,?_⟩
  · simp only [lvur3,hm,div_one,abs_of_nonneg (show 0 ≤ 1+l/2+w/2-1 by linarith),
      abs_of_nonneg (show 0 ≤ 1+l/2-w/2-1 by linarith),abs_of_nonpos (show 1-l-1 ≤ 0 by linarith)]
    rw [max_eq_left (show 1+l/2+w/2-1 ≤ -(1-l-1) by linarith),
      max_eq_left (show 1+l/2-w/2-1 ≤ -(1-l-1) by linarith)]
    ring
  · rw [normalized_invariant (hm.symm ▸ one_ne_zero),hm,div_one,div_one]
    congr 1 <;> ring
  · constructor
    · intro h; linarith [h.2.1]
    · intro h; exact ⟨by linarith,by linarith,by linarith⟩

/-- A single negative-singleton family fills the entire invariant interval. -/
theorem negative_family_range {l : ℝ} (hl : 0 < l) (h1 : l < 1) (z : ℝ) :
    (∃ w, 0 ≤ w ∧ w ≤ l ∧ w < 1-l ∧ reducedShape (-l) w=z) ↔
      z ≤ topShape l ∧ (if l < 1/2 then (lowH l)^2 ≤ z else 0 < z) := by
  let f := reducedShape (-l)
  have hf : Continuous f := by unfold f reducedShape; fun_prop (disch := intros; positivity)
  have htop : f 0=topShape l := by unfold f reducedShape topShape; ring_nf
  have hzero : f (1-l)=0 := by unfold f reducedShape; ring_nf
  have hmono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1-l) : f y ≤ f x := by
    rcases hxy.eq_or_lt with h|h
    · rw [h]
    · apply (reduced_strictAnti (by linarith) hx h ?_).le
      nlinarith [mul_nonneg (show 0 ≤ 1-l-y by linarith) (show 0 ≤ 1-l+y by linarith)]
  have hcap : 0 ≤ 1-l := by linarith
  by_cases hh : l < 1/2
  · rw [ite_eq_left hh]
    have hrad : 0 ≤ 1-4*l^2 := by nlinarith [mul_nonneg (show 0 ≤ 1-2*l by linarith) (show 0 ≤ 1+2*l by positivity)]
    have hend : f l=(lowH l)^2 := by
      unfold f reducedShape lowH
      rw [div_pow,sq_sqrt hrad]
      congr 1 <;> ring
    rw [← htop,← hend]
    constructor
    · rintro ⟨w,hw,hwl,_,rfl⟩
      exact ⟨hmono le_rfl hw (by linarith),hmono hw hwl (by linarith)⟩
    · rintro ⟨ht,hb⟩
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hl.le hf.continuousOn ⟨hb,ht⟩
      exact ⟨w,hw.1,hw.2,by linarith [hw.2],he⟩
  · rw [ite_eq_right hh,← htop]
    constructor
    · rintro ⟨w,hw,_,hcap',rfl⟩
      refine ⟨hmono le_rfl hw hcap'.le,?_⟩
      rw [← hzero]
      apply reduced_strictAnti (by linarith) hw hcap'
      ring_nf
      norm_num
    · rintro ⟨ht,hb⟩
      obtain ⟨w,hw,he⟩ := intermediate_value_Icc' hcap hf.continuousOn ⟨hzero.symm ▸ hb.le,ht⟩
      have hne : w ≠ 1-l := by rintro rfl; linarith
      exact ⟨w,hw.1,by linarith [hw.2],lt_of_le_of_ne hw.2 hne,he⟩
end VUFBounds

namespace VUFBounds
open Real

theorem ordered_max_shape {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hs : 0 < shape a b c) (hl : 0 < lvur3 a b c) (h1 : lvur3 a b c < 1) :
    shape a b c ≤ topShape (lvur3 a b c) ∧ (shape a b c=topShape (lvur3 a b c) ↔ a=b) := by
  obtain ⟨d,w,he,_,_,hd,hr,_,himp⟩ := ordered_shape_data hc hcb hba hs
  refine ⟨hr ▸ he ▸ reduced_upper (w:=w) hd.le,?_⟩
  constructor
  · intro hh
    exact himp (reduced_top_equality hd (he.symm ▸ hl) (he.symm ▸ h1) (hr.symm.trans (he.symm ▸ hh)))
  · rintro rfl
    let m := mean3 a a c
    have hm : 0 < m := by unfold m mean3; linarith
    have hsum : 3*m=a+a+c := by unfold m mean3; ring
    have hl' : lvur3 a a c= -(c-m)/m := by
      change max (max (|a-m|/m) (|a-m|/m)) (|c-m|/m) = _
      rw [max_self,abs_of_nonpos (show c-m ≤ 0 by linarith),abs_of_nonneg (show 0 ≤ a-m by linarith),
        max_eq_right ((div_le_div_iff_of_pos_right hm).mpr (by linarith))]
    have hm' : mean3 c a a=m := by unfold m mean3; ring
    have hp : shape a a c=shape c a a := by unfold shape; ring
    rw [hp, normalized_invariant (hm'.symm ▸ hm.ne'), hm',sub_self,zero_div,hl']
    unfold reducedShape topShape
    ring

theorem ordered_min_shape {a b c : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a)
    (hs : 0 < shape a b c) (hl : 0 < lvur3 a b c) (hh : lvur3 a b c < 1/2) :
    (lowH (lvur3 a b c))^2 ≤ shape a b c ∧
      (shape a b c=(lowH (lvur3 a b c))^2 ↔ 2*b=a+c) := by
  let h := sqrt (shape a b c)
  let l := lvur3 a b c
  have he : h^2=shape a b c := sq_sqrt hs.le
  obtain ⟨hb,ha⟩ := ordered_residual hc hcb hba (sqrt_pos_of_pos hs) he.symm
  obtain ⟨_,_,hz⟩ := lowH_spec hl hh
  have hd : 0 < (1+2*l^2/3)^2 := by positivity
  change 0 ≤ residual h l at hb
  change residual h l=0 ↔ _ at ha
  change residual (lowH l) l=0 at hz
  change (lowH l)^2 ≤ shape a b c ∧ (shape a b c=(lowH l)^2 ↔ _)
  rw [← he,← ha]
  unfold residual at *
  refine ⟨(mul_le_mul_iff_left₀ hd).mp (by linarith),?_⟩
  constructor
  · intro heq; rwa [heq]
  · intro heq
    exact mul_right_cancel₀ hd.ne' (by linarith)
end VUFBounds
