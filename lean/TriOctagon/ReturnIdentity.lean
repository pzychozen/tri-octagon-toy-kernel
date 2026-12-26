module

public import TriOctagon.Graph
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith

/-!
Exact-real comparison between a normalized packet and the current triad.
The same argument applies to any complex inner product space. A perfect
shape match does not identify the emitter. No delay dynamics are assumed.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnIdentity
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def relative (x y : E) := ‖⟪x, y⟫_ℂ‖ ^ 2
def bearing (x y : E) := max 0 (⟪x, y⟫_ℂ).re ^ 2
def accept (threshold : ℝ) (x y : E) := threshold ≤ relative x y

theorem range_unit {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0 ≤ relative x y ∧ relative x y ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx,hy,one_mul] at h
  exact ⟨sq_nonneg _, by unfold relative; nlinarith [norm_nonneg (⟪x, y⟫_ℂ)]⟩

theorem rotate (x y : E) (a : ℂ) (ha : ‖a‖ = 1) :
    relative x (a • y) = relative x y := by
  rw [relative, inner_smul_right, norm_mul, ha, one_mul]
  rfl

theorem same_decision (x y : E) (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) :
    accept t x (a • y) ↔ accept t x y := by
  rw [accept, rotate x y a ha, accept]

theorem unit_match {x : E} (hx : ‖x‖ = 1) :
    relative x x = 1 ∧ bearing x x = 1 := by
  simp [relative,bearing,inner_self_eq_norm_sq_to_K,hx]

theorem opposite_match {x : E} (hx : ‖x‖ = 1) :
    relative x (-x) = 1 ∧ bearing x (-x) = 0 := by
  simp [relative,bearing,inner_neg_right,inner_self_eq_norm_sq_to_K,hx]

theorem orthogonal {x y : E} (h : ⟪x,y⟫_ℂ = 0) :
    relative x y = 0 ∧ bearing x y = 0 := by
  simp [relative,bearing,h]

theorem projection_error {x : E} (hx : ‖x‖ = 1) (y : E) :
    ‖y - ⟪x,y⟫_ℂ • x‖ ^ 2 = ‖y‖ ^ 2 - relative x y := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,← inner_conj_symm (𝕜 := ℂ) y x,
      norm_smul,hx,mul_one]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  change ‖y‖ ^ 2 - 2 * ‖⟪x,y⟫_ℂ‖ ^ 2 + ‖⟪x,y⟫_ℂ‖ ^ 2 = ‖y‖ ^ 2 - ‖⟪x,y⟫_ℂ‖ ^ 2
  ring

theorem accept_iff {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (t : ℝ) :
    accept t x y ↔ ‖y - ⟪x,y⟫_ℂ • x‖ ^ 2 ≤ 1 - t := by
  rw [projection_error hx,hy,one_pow,accept]
  constructor <;> intro h <;> linarith

/- The transport correction is exact only for this isolated graph. -/
open Native in
theorem even_transit (x : State 3) (k : ℕ) :
    (graph (2/3))^[2*k] x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, Graph.involution]

open Native in
theorem odd_transit (x : State 3) (k : ℕ) (i : ZMod 3) :
    (graph (2/3))^[2*k+1] x i = 2*Graph.mean x - x i := by
  rw [Function.iterate_succ_apply', even_transit, Graph.half_turn]

end TriOctagon.ReturnIdentity
