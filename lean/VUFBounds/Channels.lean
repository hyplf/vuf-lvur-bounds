import VUFBounds.Measured
noncomputable section
namespace VUFBounds
open Real ComplexConjugate

def channel (A B P Q : ℂ) := A*P+B*conj Q
def voltageIndex (P Q : ℂ) := lvur3 ‖P+Q‖ ‖P*omegaBar+Q*omega‖ ‖P*omega+Q*omegaBar‖

private theorem polar (z : ℂ) : (‖z‖:ℂ)*cis z.arg=z := by
  apply Complex.ext <;> simp only [cis,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] <;>
    first | exact Complex.norm_mul_cos_arg _ | exact Complex.norm_mul_sin_arg _

private theorem voltage_scale (P Q k : ℂ) (hk : k ≠ 0) : voltageIndex (k*P) (k*Q)=voltageIndex P Q := by
  have hnorm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have h (a b c : ℝ) : lvur3 (‖k‖*a) (‖k‖*b) (‖k‖*c)=lvur3 a b c := by
    have hm : mean3 (‖k‖*a) (‖k‖*b) (‖k‖*c)=‖k‖*mean3 a b c := by unfold mean3; ring
    simp only [lvur3,hm,← mul_sub,abs_mul,abs_of_pos hnorm,mul_div_mul_left _ _ hnorm.ne']
  unfold voltageIndex
  rw [← mul_add,show k*P*omegaBar+k*Q*omega=k*(P*omegaBar+Q*omega) by ring,
    show k*P*omega+k*Q*omegaBar=k*(P*omega+Q*omegaBar) by ring]
  simpa only [norm_mul] using h ‖P+Q‖ ‖P*omegaBar+Q*omega‖ ‖P*omega+Q*omegaBar‖

private theorem index_polar {v : ℝ} (hv : 0 ≤ v) (h1 : v < 1) (α φ : ℝ) :
    voltageIndex (cis α) ((v:ℂ)*cis (α+φ))=lvur v φ := by
  have hn : cis α ≠ 0 := by intro h; have := cis_norm α; simp [h] at this
  have he : (v:ℂ)*cis (α+φ) = cis α*negSeq v φ := by
    apply Complex.ext <;> simp [cis,negSeq,cos_add,sin_add,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he,show voltageIndex (cis α) (cis α*negSeq v φ) = voltageIndex 1 (negSeq v φ) by
    simpa only [mul_one] using voltage_scale 1 (negSeq v φ) (cis α) hn]
  have he' : voltageIndex 1 (negSeq v φ)=lineLVUR (negSeq v φ) := by
    simp [voltageIndex,lineLVUR,lineA,lineB,lineC]
  rw [he']
  rcases hv.eq_or_lt with h|h
  · subst v
    have hb : negSeq 0 φ=0 := by apply Complex.ext <;> simp [negSeq]
    have hw : ‖omega‖=1 ∧ ‖omegaBar‖=1 := by
      constructor <;> apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <;>
        rw [Complex.sq_norm,Complex.normSq_apply] <;> simp only [omega,omegaBar] <;>
        linear_combination (sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))/4
    simp [hb,lineLVUR,lineA,lineB,lineC,hw,lvur,mag]
  · exact lineLVUR_eq h h1 φ

private def invChannel (A B M N : ℂ) :=
  (conj A*M-B*conj N)/((‖A‖^2-‖B‖^2:ℝ):ℂ)

private theorem nonzero_det {A B : ℂ} (hab : ‖B‖ < ‖A‖) : ((‖A‖^2-‖B‖^2:ℝ):ℂ) ≠ 0 := by
  exact_mod_cast (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hab)).ne'

private theorem recover_input {A B : ℂ} (hab : ‖B‖ < ‖A‖) (P Q : ℂ) :
    invChannel A B (channel A B P Q) (channel A B Q P)=P := by
  unfold invChannel channel
  rw [(inverse_channels A B P Q).1]
  push_cast
  exact mul_div_cancel_left₀ _ (by exact_mod_cast nonzero_det hab)

private theorem realize_input {A B : ℂ} (hab : ‖B‖ < ‖A‖) (M N : ℂ) :
    channel A B (invChannel A B M N) (invChannel A B N M)=M := by
  have he := (inverse_channels (conj A) (-B) M N).1
  simp only [starRingEnd_self_apply,norm_neg,Complex.norm_conj,neg_mul,sub_neg_eq_add,← sub_eq_add_neg] at he
  unfold channel invChannel
  rw [map_div₀,Complex.conj_ofReal,mul_div_assoc',mul_div_assoc',← add_div,he]
  push_cast
  exact mul_div_cancel_left₀ _ (by exact_mod_cast nonzero_det hab)

private theorem ratio_polar {A B : ℂ} (hab : ‖B‖ < ‖A‖) {m : ℝ} (hm : 0 < m) (α φ v : ℝ) :
    let M := (m:ℂ)*cis α
    let N := (m:ℂ)*((v:ℂ)*cis (α+φ))
    ‖invChannel A B N M‖/‖invChannel A B M N‖ =
      trueRatio (‖B‖/‖A‖) (B/conj A).arg v φ α := by
  dsimp only
  have ha : 0 < ‖A‖ := (norm_nonneg B).trans_lt hab
  have hn : conj A ≠ 0 := by simpa using (norm_pos_iff.mp ha)
  have hk : (m:ℂ)*conj A ≠ 0 := mul_ne_zero (by exact_mod_cast hm.ne') hn
  have hz := polar (B/conj A)
  rw [norm_div,Complex.norm_conj] at hz
  have hf (x y : ℂ) : conj A*((m:ℂ)*x)-B*conj ((m:ℂ)*y) =
      ((m:ℂ)*conj A)*(x-(B/conj A)*conj y) := by
    rw [map_mul,Complex.conj_ofReal]
    field_simp
  unfold invChannel trueRatio
  dsimp only
  rw [hf,hf,hz,norm_div,norm_div,
    div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr (nonzero_det hab)),norm_mul ((m:ℂ)*conj A) _,norm_mul ((m:ℂ)*conj A) _,
    mul_div_mul_left _ _ (norm_ne_zero_iff.mpr hk)]

/-- Full phasor form of (21): the measured line magnitudes are evaluated on the
actual two mixed channels. The existential quantifiers range over true inputs. -/
theorem dft_line_interval {A B : ℂ} (hab : ‖B‖ < ‖A‖) {l : ℝ} (hl : 0 ≤ l) (hl1 : l < 1) (y : ℝ) :
    let r := ‖B‖/‖A‖
    (∃ P Q : ℂ, P ≠ 0 ∧ ‖Q‖ < ‖P‖ ∧
      voltageIndex (channel A B P Q) (channel A B Q P)=l ∧ ‖Q‖/‖P‖=y) ↔
    mixLow r (nearest (uMinus l) (invCap l) r) ≤ y ∧ y ≤ mixHigh r (invCap l) ∧ y < 1 := by
  let r := ‖B‖/‖A‖
  have ha : 0 < ‖A‖ := (norm_nonneg B).trans_lt hab
  have hr : 0 ≤ r := div_nonneg (norm_nonneg _) ha.le
  have hr1 : r < 1 := (div_lt_one ha).mpr hab
  let δ := (B/conj A).arg
  change _ ↔ mixLow r _ ≤ y ∧ y ≤ mixHigh r _ ∧ y < 1
  rw [← measured_true_interval hr hr1 hl hl1 δ y]
  have order {A B : ℂ} (hab : ‖B‖ < ‖A‖) (P Q : ℂ) (hpq : ‖Q‖ < ‖P‖) : ‖channel A B Q P‖ < ‖channel A B P Q‖ := by
    have he (x y : ℂ) : ‖channel A B x y‖^2 =
        ‖A‖^2*‖x‖^2+‖B‖^2*‖y‖^2+2*(A*(conj B)*x*y).re := by
      unfold channel
      simp only [Complex.sq_norm,Complex.normSq_add,map_mul,Complex.normSq_conj]
      congr 1
      simp [mul_comm,mul_left_comm,mul_assoc]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [he,he,show A*(conj B)*Q*P=A*(conj B)*P*Q by ring]
    nlinarith only [mul_pos (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hab))
      (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hpq))]
  constructor
  · rintro ⟨P,Q,_,hpq,hL,hy⟩
    let M := channel A B P Q
    let N := channel A B Q P
    have hNM := order hab P Q hpq
    have hm : 0 < ‖M‖ := (norm_nonneg _).trans_lt hNM
    let v := ‖N‖/‖M‖
    have hv : 0 ≤ v := div_nonneg (norm_nonneg _) hm.le
    have hv1 : v < 1 := (div_lt_one hm).mpr hNM
    let α := M.arg
    let φ := N.arg-α
    have ep : (‖M‖:ℂ)*cis α=M := polar M
    have eqn : (‖M‖:ℂ)*((v:ℂ)*cis (α+φ))=N := by
      rw [show α+φ=N.arg by dsimp [φ]; ring,← mul_assoc]
      have he : ‖M‖*v=‖N‖ := mul_div_cancel₀ _ hm.ne'
      rw [← Complex.ofReal_mul,he,polar]
    have hi := voltage_scale (cis α) ((v:ℂ)*cis (α+φ)) (‖M‖:ℂ) (by exact_mod_cast hm.ne')
    rw [ep,eqn,index_polar hv hv1] at hi
    have hratio := ratio_polar hab hm α φ v
    dsimp only at hratio
    rw [ep,eqn] at hratio
    change ‖invChannel A B (channel A B Q P) (channel A B P Q)‖ /
      ‖invChannel A B (channel A B P Q) (channel A B Q P)‖ = _ at hratio
    rw [recover_input hab,recover_input hab] at hratio
    exact ⟨v,φ,α,hv,hv1,hi.symm.trans hL,hratio.symm.trans hy⟩
  · rintro ⟨v,φ,α,hv,hv1,hL,hy⟩
    let M := cis α
    let N := (v:ℂ)*cis (α+φ)
    let P := invChannel A B M N
    let Q := invChannel A B N M
    have hratio := ratio_polar hab (show (0:ℝ) < 1 by norm_num) α φ v
    simp only [Complex.ofReal_one,one_mul] at hratio
    have hpq : ‖Q‖ < ‖P‖ := by
      have hnm : ‖N‖ < ‖M‖ := by
        simpa [N,M,norm_mul,cis_norm,abs_of_nonneg hv] using hv1
      have h' : ‖channel (conj A) (-B) N M‖ < ‖channel (conj A) (-B) M N‖ := by
        exact order (by simpa using hab) M N hnm
      unfold P Q invChannel
      rw [norm_div,norm_div,div_lt_div_iff_of_pos_right (norm_pos_iff.mpr (nonzero_det hab))]
      simpa only [channel,neg_mul,sub_eq_add_neg] using h'
    refine ⟨P,Q,norm_pos_iff.mp ((norm_nonneg _).trans_lt hpq),hpq,?_,hratio.trans hy⟩
    rw [show channel A B P Q=M from realize_input hab M N,show channel A B Q P=N from realize_input hab N M]
    exact (index_polar hv hv1 α φ).trans hL
end VUFBounds
