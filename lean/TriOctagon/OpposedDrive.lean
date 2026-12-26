module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Opposed modulation at fixed spatial sample points. A linear response
is an explicit hypothesis encoded by the definition of field. This does
not model a change in the field templates or any mechanical response.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.OpposedDrive

def plus (x : ℝ) := 1+x
def minus (x : ℝ) := 1-x
def overlap (x : ℝ) := plus x * minus x
def imbalance (x : ℝ) := plus x - minus x

theorem fixed_sum (x : ℝ) : plus x + minus x = 2 := by unfold plus minus; ring

theorem exchange (x : ℝ) : plus (-x) = minus x ∧ minus (-x) = plus x := by
  simp [plus,minus,sub_eq_add_neg]

theorem nonnegative (x : ℝ) : 0 ≤ plus x ∧ 0 ≤ minus x ↔ -1 ≤ x ∧ x ≤ 1 := by
  unfold plus minus
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem product (x : ℝ) : overlap x = 1-x^2 := by unfold overlap plus minus; ring

theorem difference (x : ℝ) : imbalance x = 2*x := by unfold imbalance plus minus; ring

theorem squared_difference (x : ℝ) : imbalance x ^ 2 = 4*x^2 := by rw [difference]; ring

theorem reversal (x : ℝ) :
    overlap (-x) = overlap x ∧ imbalance (-x) = -imbalance x := by
  simp [product,difference]

theorem ambiguity (x y : ℝ) : overlap x = overlap y ↔ x = y ∨ x = -y := by
  rw [product,product,sub_right_inj,sq_eq_sq_iff_eq_or_eq_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def field (x : ℝ) (a b : V) := plus x • a + minus x • b

theorem residual (x : ℝ) (a b : V) : field x a b - (a+b) = x • (a-b) := by
  rw [field,plus,minus,add_smul,sub_smul,one_smul,one_smul,smul_sub]
  abel

theorem squared_error (x : ℝ) (a b : V) :
    ‖field x a b - (a+b)‖ ^ 2 = x^2 * ‖a-b‖ ^ 2 := by
  rw [residual,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem error_from_overlap (x : ℝ) (a b : V) :
    ‖field x a b - (a+b)‖ ^ 2 = (1 - overlap x) * ‖a-b‖ ^ 2 := by
  rw [squared_error,product,sub_sub_cancel]

theorem exact_balance (x : ℝ) (a b : V) :
    field x a b = a+b ↔ x = 0 ∨ a = b := by
  rw [← sub_eq_zero,residual,smul_eq_zero,sub_eq_zero]

theorem reversal_cancel (x : ℝ) (a b : V) :
    field x a b + field (-x) a b = (2:ℝ) • (a+b) := by
  rw [field,field,(exchange x).1,(exchange x).2,smul_add,← fixed_sum x,add_smul,add_smul]
  abel

end TriOctagon.OpposedDrive
