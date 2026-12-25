module

public import TriOctagon.Native
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! Atlas 09. The closed componentwise ball, deterministic profile only. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bound
open Native
variable {n : ℕ}

def peak : ℝ := 2 * Real.sqrt 15 / 3
def B : ℝ := 6/5 + 4 * Real.sqrt 15 / 9
def Inside (x : State n) : Prop := ∀ i, ‖x i‖ ≤ 3
def Admissible (k : Wells n) : Prop := ∀ i, 0 ≤ k i ∧ k i ≤ 8

theorem peak_sq : peak^2 = 20/3 := by
  unfold peak
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]
  norm_num

theorem peak_range : 0 ≤ peak ∧ peak < 3 := by
  constructor
  · unfold peak
    positivity
  · nlinarith [peak_sq]

theorem strict_margin : B < 3 := by
  unfold B
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15)]

theorem gap (r : ℝ) :
    B - ((1-r^2/20)*r + 6/5) = (r-peak)^2 * (r+2*peak) / 20 := by
  have h : B = 6/5 + 2*peak/3 := by unfold B peak; ring
  rw [h]
  linear_combination (3*r/20 - peak/10) * peak_sq

theorem scalar_bound (r : ℝ) (hr : 0 ≤ r) : (1-r^2/20)*r + 6/5 ≤ B := by
  apply sub_nonneg.mp
  rw [gap]
  have := peak_range.1
  positivity

theorem collect (k : Wells n) (x : State n) (i : ZMod n) :
    pre (1/20) (1/5) k x i =
    (((12+k i-‖x i‖^2)/20:ℝ):ℂ)*x i + (1/5:ℂ)*(x (i-1)+x (i+1)) := by
  rw [pre,lap]
  push_cast
  ring

theorem component (k : Wells n) (l : ℝ) (x : State n)
    (hk : Admissible k) (hx : Inside x) (i : ZMod n) :
    ‖step (1/20) (1/5) l k x i‖ ≤ B := by
  rw [norm_step, collect]
  refine (norm_add_le _ _).trans ?_
  have hc : 0 ≤ (12+k i-‖x i‖^2)/20 := by
    nlinarith [(hk i).1, hx i, norm_nonneg (x i)]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hf : ‖(1/5:ℂ)‖ = 1/5 := by norm_num
  rw [hf]
  apply le_trans _ (scalar_bound _ (norm_nonneg (x i)))
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by linarith [(hk i).2]) (norm_nonneg _)
  · linarith [norm_add_le (x (i-1)) (x (i+1)), hx (i-1), hx (i+1)]

theorem invariant (k : Wells n) (l : ℝ) (x : State n)
    (hk : Admissible k) (hx : Inside x) (t : ℕ) :
    Inside ((step (1/20) (1/5) l k)^[t] x) := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact fun i => (component k l _ hk ih i).trans strict_margin.le

def witness : State 3 := fun j => if j = 0 then (peak:ℂ) else 3

theorem sharp (l : ℝ) : Inside witness ∧ Admissible (n:=3) (fun _ => 8) ∧
    ‖step (1/20) (1/5) l (fun _ => 8) witness 0‖ = B := by
  have hn : ‖(peak:ℂ)‖ = peak := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg peak_range.1]
  refine ⟨?_, fun _ => by norm_num, ?_⟩
  · intro i
    unfold witness
    split
    · rw [hn]
      exact peak_range.2.le
    · norm_num
  · rw [norm_step,collect]
    have h : (0:ZMod 3) - 1 ≠ 0 := by decide
    simp only [witness, h, ite_false, ite_true, zero_add, one_ne_zero, hn]
    have he : (((12+8-peak^2)/20:ℝ):ℂ)*(peak:ℂ) + (1/5:ℂ)*(3+3) = (B:ℂ) := by
      have hb : B = (12+8-peak^2)/20 * peak + 6/5 := by
        have hg := gap peak
        rw [sub_self] at hg
        linarith
      rw [hb]
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    unfold B
    positivity

end TriOctagon.Bound
