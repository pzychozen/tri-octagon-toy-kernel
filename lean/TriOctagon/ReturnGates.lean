module

public import TriOctagon.Boundary
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
Two independently fitted 043 contact observers with a relative 30° offset.
On a 30° sector put t=(1−√3 tan θ)/2 and similarly for 30°−θ.
The tangent subtraction law gives (2−t)u=1−2t. We use this reduced chart
as the hypothesis. Angular coverage need not equal packet reception.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnGates
open Gate

def Pair (t u : ℝ) := Sector t ∧ Sector u ∧ (2-t)*u = 1-2*t
def mid := 2 - Real.sqrt 3
def joinScale := (1 + Real.sqrt 3) / 3
def level := 3*(Real.sqrt 3 - 1)

private theorem sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private theorem bounds : 17/10 < Real.sqrt 3 ∧ Real.sqrt 3 < 7/4 := by
  constructor <;> nlinarith [sq, Real.sqrt_nonneg 3]

theorem exchange {t u : ℝ} (h : Pair t u) : Pair u t := by
  exact ⟨h.2.1, h.1, by nlinarith [h.2.2]⟩

theorem midpoint : Pair mid mid := by
  unfold Pair Sector mid
  refine ⟨⟨by linarith [bounds.2],by linarith [bounds.1]⟩,
    ⟨by linarith [bounds.2],by linarith [bounds.1]⟩,?_⟩
  nlinarith [sq]

theorem straddle {t u : ℝ} (h : Pair t u) :
    t ≤ mid ∧ mid ≤ u ∨ u ≤ mid ∧ mid ≤ t := by
  have id : (2-t)*(u-mid) = (2-mid)*(mid-t) := by nlinarith [h.2.2, midpoint.2.2]
  have ht : 0 < 2-t := by linarith [h.1.2]
  have hm : 0 < 2-mid := by linarith [midpoint.1.2]
  rcases le_total t mid with lo|hi
  · exact Or.inl ⟨lo,sub_nonneg.mp ((mul_nonneg_iff_of_pos_left ht).mp
      (id ▸ mul_nonneg hm.le (sub_nonneg.mpr lo) : 0 ≤ (2-t)*(u-mid)))⟩
  · apply Or.inr
    have hz : (2-t)*(u-mid) ≤ 0 := by rw [id]; exact mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hi)
    refine ⟨?_,hi⟩
    by_contra! hup
    exact (mul_pos ht (sub_pos.mpr hup)).not_ge hz

theorem calibration : joinScale * level = 2 := by
  unfold joinScale level
  nlinarith [sq]

theorem near_support {t : ℝ} (h : Sector t) (a : t ≤ mid) : level ≤ f₂ t := by
  unfold f₂
  rw [← sub_le_iff_le_add']
  apply Real.le_sqrt_of_sq_le
  have e : 0 ≤ 7*Real.sqrt 3-10-t := by linarith [bounds.1,h.2]
  unfold mid at a
  unfold level
  nlinarith [sq, mul_nonneg (sub_nonneg.mpr a) e]

theorem far_support {t : ℝ} (h : Sector t) (a : mid ≤ t) :
    f₁ t ≤ level ∧ f₂ t ≤ level ∧ f₃ t ≤ level := by
  unfold mid at a
  unfold f₁ f₂ f₃ level
  have e : 0 ≤ 7*Real.sqrt 3-10-t := by linarith [bounds.1,h.2]
  have b : 0 ≤ 1-t-(2-Real.sqrt 3) := by linarith [bounds.1,h.2]
  have c : 0 ≤ t+6*Real.sqrt 3-19/2 := by linarith [bounds.1,h.1]
  refine ⟨?_,?_,?_⟩
  · rw [← le_sub_iff_add_le']
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [bounds.1],by nlinarith [sq,bounds.2,mul_nonneg (sub_nonneg.mpr a) b]⟩
  · rw [← le_sub_iff_add_le']
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [bounds.1,h.1],by nlinarith [sq,mul_nonneg (sub_nonneg.mpr a) e]⟩
  · rw [← le_sub_iff_add_le']
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [bounds.1,h.2],by nlinarith [sq,bounds.2,mul_nonneg (sub_nonneg.mpr h.2) c]⟩

theorem past_join {s t : ℝ} (hs : joinScale < s) (h : Sector t) (a : t ≤ mid) :
    Opens s t := by
  have s0 : 0 ≤ s := by unfold joinScale at hs; linarith [bounds.1]
  have v : 0 < level := by unfold level; linarith [bounds.1]
  exact Or.inr (Or.inl (calibration ▸ (mul_lt_mul_of_pos_right hs v).trans_le
    (mul_le_mul_of_nonneg_left (near_support h a) s0)))

theorem before_join {s t : ℝ} (hs : 0 ≤ s) (l : s ≤ joinScale) (h : Sector t) (a : mid ≤ t) :
    ¬ Opens s t := by
  obtain ⟨ha,hb,hc⟩ := far_support h a
  have cap := mul_le_mul_of_nonneg_right l (show 0 ≤ level by unfold level; linarith [bounds.1])
  rw [calibration] at cap
  rintro (h₁|h₂|h₃)
  · exact h₁.not_ge ((mul_le_mul_of_nonneg_left ha hs).trans cap)
  · exact h₂.not_ge ((mul_le_mul_of_nonneg_left hb hs).trans cap)
  · exact h₃.not_ge ((mul_le_mul_of_nonneg_left hc hs).trans cap)

theorem simultaneous {s : ℝ} (hs : 0 ≤ s) :
    (∃ t u, Pair t u ∧ Opens s t ∧ Opens s u) ↔ joinScale < s := by
  constructor
  · rintro ⟨t,u,h,a,b⟩
    by_contra! hl
    rcases straddle h with ha|hb
    · exact before_join hs hl h.2.1 ha.2 b
    · exact before_join hs hl h.1 hb.2 a
  · intro hi
    have o := past_join hi midpoint.1 le_rfl
    exact ⟨mid,mid,midpoint,o,o⟩

theorem no_blind_angles {s : ℝ} (hs : 0 ≤ s) :
    (∀ t u, Pair t u → Opens s t ∨ Opens s u) ↔ joinScale < s := by
  constructor
  · intro h
    by_contra! hl
    exact (h mid mid midpoint).elim (before_join hs hl midpoint.1 le_rfl)
      (before_join hs hl midpoint.1 le_rfl)
  · intro hi t u h
    rcases straddle h with ha|hb
    · exact Or.inl (past_join hi h.1 ha.1)
    · exact Or.inr (past_join hi h.2.1 hb.1)

/-- Squared radius of the contact arc sphere, with outer width set to one.
    The sector parameter t is measured in each local frame. -/
def fittedSq (s t : ℝ) := s^2*(3+(1-2*t)^2)/32

theorem common_cap : fittedSq joinScale mid = 1/12 := by
  unfold fittedSq joinScale mid
  linear_combination (((Real.sqrt 3)^2 - Real.sqrt 3 + 1)/72) * sq

theorem common_radius {s t u b : ℝ} (hs : 0 ≤ s) (lo : s ≤ joinScale)
    (h : Pair t u) (a : b ≤ fittedSq s t) (c : b ≤ fittedSq s u) : b ≤ 1/12 := by
  have cap (v : ℝ) (hv : Sector v) (d : mid ≤ v) : fittedSq s v ≤ 1/12 := by
    rw [← common_cap]
    unfold fittedSq
    exact div_le_div_of_nonneg_right (mul_le_mul (by nlinarith)
      (by nlinarith [hv.2]) (by positivity) (by positivity)) (by norm_num)
  rcases straddle h with ha|hb
  · exact c.trans (cap u h.2.1 ha.2)
  · exact a.trans (cap t h.1 hb.2)

theorem example_on : Opens (21/25) 0 := by
  have q : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have a : 7/5 < Real.sqrt 2 := by nlinarith [q, Real.sqrt_nonneg 2]
  apply Or.inl
  norm_num [f₁]
  linarith

theorem example_scale : 21/25 < joinScale := by
  unfold joinScale
  linarith [bounds.1]

theorem example_off : ¬ Opens (21/25) (1/2) :=
  before_join (by norm_num) example_scale.le (by norm_num [Sector]) midpoint.1.2

/-- The 12 samples at 30° spacing hit the two observers alternately. -/
def sample (i : ℕ) : ℝ := if i%2 = 0 then 1/2 else 0

theorem alternate (i : ℕ) :
    Pair (sample i) (sample (i+1)) ∧
    (Opens (21/25) (sample i) ↔ i%2 = 1) ∧
    (Opens (21/25) (sample (i+1)) ↔ i%2 = 0) := by
  by_cases a : i%2 = 0
  · have b : (i+1)%2 ≠ 0 := by omega
    norm_num [sample,a,b,Pair,Sector,example_on,example_off]
  · have b : (i+1)%2 = 0 := by omega
    have c : i%2 = 1 := by omega
    norm_num [sample,a,b,c,Pair,Sector,example_on,example_off]

theorem six_and_six :
    ((Finset.range 12).filter (fun i => i%2 = 0)).card = 6 ∧
    ((Finset.range 12).filter (fun i => i%2 = 1)).card = 6 ∧
    ((Finset.range 12).filter (fun i => i%2 = 0 ∨ i%2 = 1)).card = 12 := by
  decide

/-- Shifting this same 30° sampling grid by 15° misses both every time. -/
theorem grid_miss : Pair mid mid ∧ ¬ Opens (21/25) mid :=
  ⟨midpoint, before_join (by norm_num) example_scale.le midpoint.1 le_rfl⟩

end TriOctagon.ReturnGates
