module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/- The a,b,c below are changes of the three named route probabilities.
   The change in the fourth probability, silence, is -(a+b+c). -/
@[expose] public section
namespace TriOctagon.NGI26

theorem forecast_distance (a b c : ℝ) :
    let m := a+b+c
    let x := a-(b+c)/2
    let y := Real.sqrt 3 * (b-c)/2
    (4*m^2+2*(x^2+y^2))/3 = (-m)^2 + a^2+b^2+c^2 := by
  dsimp only
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linear_combination ((b-c)^2 / 6) * h

theorem read_pins (a b c : ℝ) :
    let m := a+b+c
    let x := a-(b+c)/2
    let y := Real.sqrt 3 * (b-c)/2
    (m+2*x)/3 = a ∧ (m-x+Real.sqrt 3*y)/3 = b ∧ (m-x-Real.sqrt 3*y)/3 = c := by
  dsimp only
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination ((b-c)/6)*h
  · linear_combination ((c-b)/6)*h

-- One immutable launch record, a mutable forecast, and the realized score.
theorem split_revision (initial current realized : ℝ) :
    realized - initial = (current - initial) + (realized - current) := by ring

-- If two futures share the decision record and have opposite strict winners,
-- no deterministic action based only on that record can win both futures.
theorem distinct_winners {α : Type} (choose : α → Bool) (x y : α)
    (same : x = y) : ¬(choose x = true ∧ choose y = false) := by
  rintro ⟨a,b⟩
  rw [same, b] at a
  contradiction

end TriOctagon.NGI26
