module

public import TriOctagon.HistoryChart

/-! HISTORY §§5, 7.1. An invariant set for the three literal profiles.
This is a new exact comparison, separate from the reported P3 samples. -/
@[expose] public section
noncomputable section
namespace TriOctagon.HistoryChart
open Historical Native Symmetry HistoryRows

abbrev Levels := Site → ℝ
def box (r : Levels) := ∀ i, 1/2 ≤ r i ∧ r i ≤ 3
def lift (r : Levels) : Tri := fun i => r i
def next (a : Profile) (r : Levels) : Levels := fun i =>
  3/5 * r i + r i * (wells a i - r i ^ 2)/20 + (r (i-1)+r (i+1))/5

theorem range (a : Profile) (i : Site) : 7/10 ≤ wells a i ∧ wells a i ≤ 13/2 := by
  cases a <;> simp only [wells] <;> split_ifs <;> norm_num

theorem invariant (a : Profile) {r : Levels} (h : box r) : box (next a r) := by
  intro i
  obtain ⟨hl,hu⟩ := h i
  obtain ⟨kl,ku⟩ := range a i
  have hp : 0 ≤ r i := by linarith
  unfold next
  constructor
  · have chord := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
      (show 0 ≤ r i+7/2 by linarith)
    linarith [(h (i-1)).1,(h (i+1)).1,mul_le_mul_of_nonneg_left kl hp]
  · have tangent := mul_nonneg (sq_nonneg (r i - 5/2)) (show 0 ≤ r i+5 by linarith)
    linarith [(h (i-1)).2,(h (i+1)).2,mul_le_mul_of_nonneg_left ku hp]

theorem positive_step (a : Profile) {r : Levels} (h : box r) :
    pre (1/20) (1/5) (wells a) (lift r) = lift (next a r) := by
  funext i
  have hi : 0 ≤ r i := by linarith [(h i).1]
  simp only [pre,lift,lap,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hi,next]
  push_cast
  ring

theorem aligned (a : Profile) {r : Levels} (h : box r) {c : ℂ} (hc : ‖c‖ = 1) :
    step (1/20) (1/5) (1/1000) (wells a) (rotate c (lift r)) =
      rotate c (lift (next a r)) := by
  have hp (j) : 0 < next a r j := by linarith [(invariant a h j).1]
  have hn (i) : pre (1/20) (1/5) (wells a) (lift r) i ≠ 0 := by
    rw [positive_step a h]
    simp [lift,(hp i).ne']
  have ha (j) : (lift (next a r) j).arg = 0 := Complex.arg_ofReal_of_nonneg (hp j).le
  rw [step_rotate _ _ _ _ _ hc hn,step,positive_step a h]
  funext i
  simp [rotate,sync,turn,kick,pair,ha]

def levels (a : Profile) (r : Levels) (n : ℕ) := (next a)^[n] r

theorem remains (a : Profile) {r : Levels} (h : box r) (n : ℕ) : box (levels a r n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [levels,Function.iterate_succ_apply']
    exact invariant a ih

theorem orbit (a : Profile) {r : Levels} (h : box r) (n : ℕ) {c : ℂ} (hc : ‖c‖ = 1) :
    raw a (rotate c (lift r)) n = rotate c (lift (levels a r n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold raw at *
    rw [Function.iterate_succ_apply',ih,aligned a (remains a h n) hc,levels,levels,
      Function.iterate_succ_apply']

end TriOctagon.HistoryChart
