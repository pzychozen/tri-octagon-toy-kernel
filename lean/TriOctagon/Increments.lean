module

public import TriOctagon.Descent
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Vanishing prestage increments on the admitted native trajectory

Completing squares gives a lower bound independent of the initial state.
Summing the descent inequality bounds all partial sums of squared increments.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Bearings Filter Topology

def lowerEnergy : ℝ := 1/10 * ∑ i, -(phaseWells i)^2 / 4

theorem potential_lower (x : Tri) : lowerEnergy ≤ potential x := by
  unfold lowerEnergy potential energy
  apply le_add_of_le_of_nonneg
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro i _
    linarith only [sq_nonneg (intensities x i - phaseWells i)]
  · unfold edge
    positivity

theorem increment_budget {x : Tri} (hx : Admitted x) (n : ℕ) :
    (16869/20000) * (∑ m ∈ Finset.range n, prestageSq (phaseStep^[m] x)) ≤
      potential x - potential (phaseStep^[n] x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Function.iterate_succ_apply']
    linarith only [ih,descent (all_steps hx n).2.1]

theorem summable_prestageSq {x : Tri} (hx : Admitted x) :
    Summable (fun n : ℕ => prestageSq (phaseStep^[n] x)) := by
  apply summable_of_sum_range_le (c := (potential x - lowerEnergy) * 20000 / 16869)
  · exact fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · intro n
    linarith only [increment_budget hx n,potential_lower (phaseStep^[n] x)]

theorem summable_increment_sq {x : Tri} (hx : Admitted x) (i : Site) :
    Summable (fun n : ℕ => ‖stage (phaseStep^[n] x) i - (phaseStep^[n] x) i‖^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (summable_prestageSq hx)
  intro n
  exact Finset.single_le_sum (f := fun j =>
    ‖stage (phaseStep^[n] x) j - (phaseStep^[n] x) j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem increments {x : Tri} (hx : Admitted x) (i : Site) :
    Tendsto (fun n : ℕ => stage (phaseStep^[n] x) i - (phaseStep^[n] x) i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (summable_increment_sq hx i).tendsto_atTop_zero.sqrt

end TriOctagon.NPC
