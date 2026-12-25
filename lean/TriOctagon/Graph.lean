module

public import TriOctagon.Native

/-! The balanced component and transverse plane of the isolated face graph. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Graph
open Native

def total (x : State 3) : ℂ := x 0 + x 1 + x 2
def mean (x : State 3) : ℂ := total x / 3
def multiplier (g : ℝ) : ℝ := 1 - 3*g

theorem lap_total (x : State 3) (i : ZMod 3) : lap x i = total x - 3*x i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · change x 2 + x 1 - 2*x 0 = x 0+x 1+x 2 - 3*x 0
    ring
  · change x 0 + x 2 - 2*x 1 = x 0+x 1+x 2 - 3*x 1
    ring
  · change x 1 + x 0 - 2*x 2 = x 0+x 1+x 2 - 3*x 2
    ring

theorem mean_preserved (g : ℝ) (x : State 3) : mean (graph g x) = mean x := by
  unfold mean total
  simp only [graph, lap_total, total]
  ring

theorem transverse (g : ℝ) (x : State 3) (i : ZMod 3) :
    graph g x i - mean (graph g x) = (multiplier g : ℂ)*(x i - mean x) := by
  rw [mean_preserved, graph, lap_total, multiplier, mean]
  push_cast
  ring

theorem transverse_iterate (g : ℝ) (x : State 3) (i : ZMod 3) (t : ℕ) :
    (graph g)^[t] x i = mean x + (multiplier g : ℂ)^t * (x i - mean x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, transverse, mean_preserved, pow_succ, mul_assoc]

theorem difference (g : ℝ) (x : State 3) (i j : ZMod 3) :
    graph g x i - graph g x j = (multiplier g : ℂ)*(x i - x j) := by
  simp only [graph, lap_total, multiplier]
  push_cast
  ring

/-- The half-turn about the constant axis acts on real and imaginary parts separately. -/
theorem half_turn (x : State 3) (i : ZMod 3) :
    graph (2/3) x i = 2 * mean x - x i := by
  rw [graph, lap_total, mean]
  push_cast
  ring

theorem involution (x : State 3) : graph (2/3) (graph (2/3) x) = x := by
  funext i
  rw [half_turn, mean_preserved, half_turn]
  ring

theorem experimental_gain : multiplier (1667/2500) = -2501/2500 := by
  norm_num [multiplier]

/-- A nonzero radial update can destroy the involution even on the balanced axis. -/
theorem nonlinear_witness :
    let x : State 3 := fun _ => 2
    let F := step 1 (2/3) 0 (fun _ => 1)
    F (F x) 0 = 56 ∧ F (F x) ≠ x := by
  dsimp only
  have h : step (n:=3) 1 (2/3) 0 (fun _ => 1) (fun _ => 2) = fun _ => -4 := by
    funext i
    rw [step, sync_off]
    norm_num [pre,lap]
  rw [h]
  have e : step (n:=3) 1 (2/3) 0 (fun _ => 1) (fun _ => -4) 0 = 56 := by
    rw [step,sync_off]
    norm_num [pre,lap]
  refine ⟨e, fun hh => ?_⟩
  rw [hh] at e
  norm_num at e

end TriOctagon.Graph
