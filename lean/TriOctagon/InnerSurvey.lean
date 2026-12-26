module

public import TriOctagon.HoldSignal

/-! NGI 28. The alternative is the ordinary, synchronized recording.
    Independently, the score bounds concern a finite set of known actions. -/
@[expose] public section
namespace TriOctagon.InnerSurvey

-- Positive pole has residue 1. Negative pole has residue 2.
def letter (u : Fin 3) (q : Bool) : Fin 3 := u - (if q then 1 else 2)
def ordinary (u g : Fin 3) (q : Bool) := letter u (if u = g then !q else q)

theorem missing_letter : ∀ (u g : Fin 3) (q : Bool),
    ordinary u g q ≠ letter g q := by decide

theorem hold_identifies_pin : ∀ (u g : Fin 3) (q : Bool),
    letter u q = letter g q ↔ u = g := by decide

theorem exactly_two : ∀ (d g : Fin 3) (q : Bool),
    (∃ u, ordinary u g q = d) ↔ d ≠ letter g q := by decide

theorem unknown_sign : ∀ d g : Fin 3, ∃ q : Bool, ∃ u, ordinary u g q = d := by decide

theorem ambiguous_stays : ∀ (d g : Fin 3) (after : Bool),
    ∃ q : Bool, ∃ u, ordinary u g q = d ∧ (if u = g then !q else q) = after := by decide

theorem sign_error : ∀ (g : Fin 3) (q : Bool), ordinary g g q = letter g (!q) := by decide

-- Once standardised by detector noise, the difference of squared errors
-- is precisely twice the product used by the equal-prior log odds.
theorem contrast (x a b : ℝ) :
    (x-a)^2 - (x-b)^2 = 2*(x-(a+b)/2)*(b-a) := by ring

theorem predicted_tie (x a : ℝ) :
    2*(x-(a+a)/2)*(a-a) = 0 := by ring

-- A fitted value table with uniform error e can lose at most 2e to an
-- alternative on the same menu. This does not assert such an error bound.
theorem policy_regret {A : Type} (est trueGain : A → ℝ) (e : ℝ)
    (cal : ∀ a, |est a - trueGain a| ≤ e) (chosen other : A)
    (best : est other ≤ est chosen) :
    trueGain other - trueGain chosen ≤ 2*e := by
  have hc := (abs_le.mp (cal chosen)).2
  have ho := (abs_le.mp (cal other)).1
  linarith

theorem abstain {A : Type} (info cost : A → ℝ)
    (unhelpful : ∀ a, info a ≤ cost a) (a : A) : info a - cost a ≤ 0 :=
  sub_nonpos.mpr (unhelpful a)

end TriOctagon.InnerSurvey
