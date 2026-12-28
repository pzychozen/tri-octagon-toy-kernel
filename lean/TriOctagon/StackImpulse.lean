module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Equal-mass impact in the Lab layer stack, in exact arithmetic.

The contact routine in notebook/TriOcta_Lab/web/return-draw.js takes chord
displacements a and b per substep and the separation n from B to A at impact.
It divides by the squared length of n, so n need not be a unit vector.
These results concern one accepted pair at the instant of impact. The contact
search, simultaneous contacts, and subsequent guide motion are outside scope.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.StackImpulse
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar multiplier of n in the velocity increment of A. -/
def impulse (a b n : V) (e : ℝ) : ℝ :=
  -(1 + e) * ⟪n, a - b⟫ / (2 * ⟪n, n⟫)

def afterA (a b n : V) (e : ℝ) : V := a + impulse a b n e • n
def afterB (a b n : V) (e : ℝ) : V := b - impulse a b n e • n

/-- Total kinetic energy divided by the common mass, in substep units. -/
def energy (a b : V) : ℝ := (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2

variable (a b n : V) (e : ℝ)

theorem unit_normal (hn : ‖n‖ = 1) :
    impulse a b n e = -(1 + e) * ⟪n, a - b⟫ / 2 := by
  rw [impulse, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

theorem momentum : afterA a b n e + afterB a b n e = a + b := by
  rw [afterA, afterB, add_assoc, add_sub_cancel]

/-- Neither body receives any tangential impulse. -/
theorem tangential (u : V) (hu : ⟪u, n⟫ = 0) :
    ⟪u, afterA a b n e⟫ = ⟪u, a⟫ ∧ ⟪u, afterB a b n e⟫ = ⟪u, b⟫ := by
  simp only [afterA, afterB, inner_add_right, inner_sub_right, real_inner_smul_right,
    hu, mul_zero, add_zero, sub_zero, and_self]

theorem restitution (hn : n ≠ 0) :
    ⟪n, afterA a b n e - afterB a b n e⟫ = -e * ⟪n, a - b⟫ := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  simp only [afterA, afterB, impulse, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

theorem separating (hn : n ≠ 0) (he : 0 ≤ e) (ha : ⟪n, a - b⟫ < 0) :
    0 ≤ ⟪n, afterA a b n e - afterB a b n e⟫ := by
  rw [restitution a b n e hn]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he) ha.le

theorem energy_loss (hn : n ≠ 0) :
    energy a b - energy (afterA a b n e) (afterB a b n e) =
      (1 - e ^ 2) * ⟪n, a - b⟫ ^ 2 / (4 * ‖n‖ ^ 2) := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  unfold energy afterA afterB
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm n a, real_inner_comm n b,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, impulse,
    real_inner_self_eq_norm_sq, inner_sub_right]
  field_simp
  ring

/-- In terms of the closing speed reported by the contact routine, before rate scaling. -/
theorem closing_loss (hn : n ≠ 0) :
    energy a b - energy (afterA a b n e) (afterB a b n e) =
      (1 - e ^ 2) / 4 * (-⟪n, a - b⟫ / ‖n‖) ^ 2 := by
  rw [energy_loss a b n e hn, div_pow, neg_sq, div_mul_div_comm]

theorem nonincrease (hn : n ≠ 0) (he : 0 ≤ e) (he' : e ≤ 1) :
    energy (afterA a b n e) (afterB a b n e) ≤ energy a b := by
  rw [← sub_nonneg, energy_loss a b n e hn]
  have h : 0 ≤ 1 - e ^ 2 := by nlinarith
  exact div_nonneg (mul_nonneg h (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))

theorem strict_loss (hn : n ≠ 0) (he : 0 ≤ e) (he' : e < 1) (ha : ⟪n, a - b⟫ < 0) :
    energy (afterA a b n e) (afterB a b n e) < energy a b := by
  rw [← sub_pos, energy_loss a b n e hn]
  have h : 0 < 1 - e ^ 2 := by nlinarith
  exact div_pos (mul_pos h (sq_pos_of_ne_zero ha.ne))
    (mul_pos (by norm_num) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))

theorem elastic (hn : n ≠ 0) :
    energy (afterA a b n 1) (afterB a b n 1) = energy a b := by
  have h := energy_loss a b n 1 hn
  simp only [one_pow, sub_self, zero_mul, zero_div] at h
  exact (sub_eq_zero.mp h).symm

end TriOctagon.StackImpulse
