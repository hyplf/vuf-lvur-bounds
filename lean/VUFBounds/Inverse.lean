import VUFBounds.Envelope
noncomputable section
namespace VUFBounds
open Real

def highH (l : ℝ) := (1-l)*sqrt (1+2*l)/(1+l^2/2)
def lowH (l : ℝ) := sqrt (1-4*l^2)/(1+2*l^2/3)
def fromH (h : ℝ) := sqrt ((1-h)/(1+h))
def uMinus (l : ℝ) := fromH (highH l)
def uPlus (l : ℝ) := fromH (lowH l)

theorem upper_mem {u : ℝ} (hu : 0 < u) (h1 : u < 1) :
    0 < upper u ∧ upper u < 1 := by
  have hs : 0 < s u := sqrt_pos_of_pos (by positivity)
  have hsq : (s u)^2 = 1+u+u^2 := sq_sqrt (by positivity)
  have hsu : 1-u < s u := by nlinarith [sq_nonneg u]
  have hd : 0 < 2*s u+(1-u) := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩

theorem highH_spec {l : ℝ} (hl : 0 < l) (h1 : l < 1) :
    0 < highH l ∧ highH l < 1 ∧ (highH l)^2 = topShape l := by
  have hh : (highH l)^2 = topShape l := by
    simp only [highH,div_pow,mul_pow,sq_sqrt (show 0 ≤ 1+2*l by positivity),topShape]
    ring
  have hp : 0 < highH l := div_pos (mul_pos (sub_pos.mpr h1) (sqrt_pos_of_pos (by positivity))) (by positivity)
  refine ⟨hp,?_,hh⟩
  have htop : topShape l < 1 := topShape_strictAnti (x:=0) le_rfl hl h1 |>.trans_le (by norm_num [topShape])
  nlinarith

theorem lowH_spec {l : ℝ} (hl : 0 < l) (hh : l < 1/2) :
    0 < lowH l ∧ lowH l < highH l ∧ residual (lowH l) l = 0 := by
  have hr : 0 < 1-4*l^2 := by nlinarith [mul_pos (show 0 < 1-2*l by linarith) (show 0 < 1+2*l by positivity)]
  have hd : 0 < 1+2*l^2/3 := by positivity
  have hp : 0 < lowH l := div_pos (sqrt_pos_of_pos hr) hd
  have hs : (lowH l)^2 = (1-4*l^2)/(1+2*l^2/3)^2 := by rw [lowH,div_pow,sq_sqrt hr.le]
  have hnum : 1-4*l^2 < (1+2*l)*(1-l)^2 := by nlinarith [sq_pos_of_pos hl,mul_pos hl (sq_pos_of_pos hl)]
  have hden : (1+l^2/2)^2 ≤ (1+2*l^2/3)^2 := pow_le_pow_left₀ (by positivity) (by linarith [sq_nonneg l]) 2
  have htop := highH_spec hl (show l < 1 by linarith)
  have hlt : (lowH l)^2 < (highH l)^2 := by
    rw [hs,htop.2.2,topShape]
    exact (div_le_div_of_nonneg_left hr.le (by positivity) hden).trans_lt
      (div_lt_div_of_pos_right hnum (by positivity))
  refine ⟨hp,by nlinarith [htop.1],?_⟩
  unfold residual
  rw [hs,div_mul_cancel₀ _ (sq_pos_of_pos hd).ne']
  ring

theorem fromH_spec {h : ℝ} (hh : 0 < h) (h1 : h < 1) :
    0 < fromH h ∧ fromH h < 1 ∧ (fromH h)^2 = (1-h)/(1+h) := by
  have hd : 0 < 1+h := by positivity
  have hp : 0 < (1-h)/(1+h) := div_pos (sub_pos.mpr h1) hd
  have he : (fromH h)^2 = _ := sq_sqrt hp.le
  have hb : (1-h)/(1+h) < 1 := (div_lt_one hd).mpr (by linarith)
  exact ⟨sqrt_pos_of_pos hp,by nlinarith,he⟩

theorem inverse_order {h u : ℝ} (hh : 0 < h) (hh1 : h < 1) (hu : 0 < u) :
    (fromH h ≤ u ↔ hRatio u ≤ h) ∧ (u ≤ fromH h ↔ h ≤ hRatio u) := by
  obtain ⟨hp,_,he⟩ := fromH_spec hh hh1
  have hd : 0 < 1+h := by positivity
  have hd' : 0 < 1+u^2 := by positivity
  unfold hRatio
  constructor
  · rw [← sq_le_sq₀ hp.le hu.le,he,div_le_iff₀ hd,div_le_iff₀ hd']
    constructor <;> intro ht <;> linarith
  · rw [← sq_le_sq₀ hu.le hp.le,he,le_div_iff₀ hd,le_div_iff₀ hd']
    constructor <;> intro ht <;> linarith

private theorem upper_comparison {u l : ℝ} (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hl1 : l < 1) :
    l ≤ upper u ↔ uMinus l ≤ u := by
  obtain ⟨hh,hh1,he⟩ := highH_spec hl hl1
  obtain ⟨hp,hp1⟩ := upper_mem hu hu1
  rw [uMinus,(inverse_order hh hh1 hu).1,← sq_le_sq₀ (hRatio_mem hu hu1).1.le hh.le,
    he,← upper_invariant hu hu1]
  constructor
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [h]
    · exact (topShape_strictAnti hl.le h hp1).le
  · contrapose!
    intro h
    exact topShape_strictAnti hp.le h hl1

private theorem lower_comparison {u l : ℝ} (hu : 0 < u) (hu1 : u < 1) (hl : 0 < l) (hh : l < 1/2) :
    lower u ≤ l ↔ u ≤ uPlus l := by
  obtain ⟨hp,hpHi,hz⟩ := lowH_spec hl hh
  obtain ⟨hlow,hroot⟩ := lower_root hu hu1
  have hpos := (hRatio_mem hu hu1).1
  have hsign : 0 ≤ residual (hRatio u) l ↔ lowH l ≤ hRatio u := by
    rw [← sq_le_sq₀ hp.le hpos.le]
    unfold residual at *
    have hd : 0 < (1+2*l^2/3)^2 := by positivity
    constructor
    · intro h
      exact (mul_le_mul_iff_left₀ hd).mp (by linarith)
    · intro h
      linarith [mul_le_mul_of_nonneg_right h hd.le]
  rw [uPlus,(inverse_order hp (hpHi.trans (highH_spec hl (by linarith)).2.1) hu).2,← hsign]
  constructor
  · intro h
    rcases h.eq_or_lt with h|h
    · rw [← h,hroot]
    · linarith [residual_strictMono (h:=hRatio u) hlow.le h]
  · contrapose!
    intro h
    linarith [residual_strictMono (h:=hRatio u) hl.le h]

/-- The range includes both endpoints; the left side explicitly requires an actual angle. -/
theorem inverse_closed {l : ℝ} (hl : 0 < l) (hh : l < 1/2) (u : ℝ) :
    (0 < u ∧ u < 1 ∧ ∃ φ : ℝ, lvur u φ = l) ↔ uMinus l ≤ u ∧ u ≤ uPlus l := by
  have h1 : l < 1 := by linarith
  have hhi := highH_spec hl h1
  have hlo := lowH_spec hl hh
  have hm := fromH_spec hhi.1 hhi.2.1
  have hp := fromH_spec hlo.1 (hlo.2.1.trans hhi.2.1)
  constructor
  · rintro ⟨hu,hu1,φ,hφ⟩
    have hb := (forward_interval hu hu1).mp ⟨φ,hφ⟩
    exact ⟨(upper_comparison hu hu1 hl h1).mp hb.2,(lower_comparison hu hu1 hl hh).mp hb.1⟩
  · rintro ⟨ha,hb⟩
    have hu := hm.1.trans_le ha
    have hu1 := hb.trans_lt hp.2.1
    exact ⟨hu,hu1,(forward_interval hu hu1).mpr
      ⟨(lower_comparison hu hu1 hl hh).mpr hb,(upper_comparison hu hu1 hl h1).mpr ha⟩⟩

theorem inverse_half_open {l : ℝ} (hh : 1/2 ≤ l) (h1 : l < 1) (u : ℝ) :
    (0 < u ∧ u < 1 ∧ ∃ φ : ℝ, lvur u φ = l) ↔ uMinus l ≤ u ∧ u < 1 := by
  have hl : 0 < l := by linarith
  have hhi := highH_spec hl h1
  constructor
  · rintro ⟨hu,hu1,φ,hφ⟩
    exact ⟨(upper_comparison hu hu1 hl h1).mp ((forward_interval hu hu1).mp ⟨φ,hφ⟩).2,hu1⟩
  · rintro ⟨ha,hu1⟩
    have hu := (fromH_spec hhi.1 hhi.2.1).1.trans_le ha
    exact ⟨hu,hu1,(forward_interval hu hu1).mpr
      ⟨(lower_lt_half hu hu1).le.trans hh,(upper_comparison hu hu1 hl h1).mpr ha⟩⟩

theorem inverse_endpoints {l : ℝ} (hl : 0 < l) (hh : l < 1/2) :
    uMinus l < uPlus l ∧ (∃ φ, lvur (uMinus l) φ = l) ∧ (∃ φ, lvur (uPlus l) φ = l) := by
  obtain ⟨hp,hp1,_⟩ := highH_spec hl (by linarith : l < 1)
  obtain ⟨hq,hlt,_⟩ := lowH_spec hl hh
  have hm := fromH_spec hp hp1
  have hn := fromH_spec hq (hlt.trans hp1)
  have h : uMinus l < uPlus l := by
    change fromH _ < fromH _
    rw [← sq_lt_sq₀ hm.1.le hn.1.le,hm.2.2,hn.2.2,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨h,((inverse_closed hl hh _).mpr ⟨le_rfl,h.le⟩).2.2,
    ((inverse_closed hl hh _).mpr ⟨h.le,le_rfl⟩).2.2⟩

theorem balance_iff {u : ℝ} (hu : 0 ≤ u) (h1 : u < 1) (φ : ℝ) : lvur u φ = 0 ↔ u = 0 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    norm_num [lvur,lvur3,mean3,mag]
  · have hl := (div_le_div_iff_of_pos_right h).mp (lower_bound h h1 φ)
    have hp := (lower_root h h1).1
    constructor <;> intro he <;> linarith

theorem reading_lt_one {u : ℝ} (hu : 0 < u) (h1 : u < 1) (φ : ℝ) : lvur u φ < 1 :=
  ((div_le_div_iff_of_pos_right hu).mp (upper_bound hu h1 φ)).trans_lt (upper_mem hu h1).2
end VUFBounds

namespace VUFBounds

theorem half_open_sharp {l : ℝ} (hh : 1/2 ≤ l) (h1 : l < 1) :
    (∃ φ, lvur (uMinus l) φ=l) ∧
      ∀ ε : ℝ, 0 < ε → ∃ u φ : ℝ, 1-ε < u ∧ u < 1 ∧ lvur u φ=l := by
  obtain ⟨hh₀,hh₁,_⟩ := highH_spec (show 0 < l by linarith) h1
  have hu := (fromH_spec hh₀ hh₁).2.1
  refine ⟨((inverse_half_open hh h1 _).mpr ⟨le_rfl,hu⟩).2.2,?_⟩
  intro ε hε
  let u := max (uMinus l) (1-ε/2)
  have hup : u < 1 := max_lt hu (by linarith)
  obtain ⟨φ,hφ⟩ := ((inverse_half_open hh h1 u).mpr ⟨le_max_left _ _,hup⟩).2.2
  exact ⟨u,φ,(show 1-ε < 1-ε/2 by linarith).trans_le (le_max_right _ _),hup,hφ⟩

end VUFBounds
