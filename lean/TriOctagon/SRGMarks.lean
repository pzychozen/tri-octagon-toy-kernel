module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Two circles with twelve labelled divisions apiece and one octagon.
Local angular moments refer to the directions about each shape's own centre.
The last summand is a label for one output, not a geometric point. -/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGMarks

abbrev Marks := Fin 12 ⊕ Fin 12 ⊕ Fin 8

theorem counts :
    Fintype.card Marks = 32 ∧ Fintype.card (Marks ⊕ Unit) = 33 := by
  simp [Marks]

def moment (n k : ℕ) (z r : ℂ) := ∑ j ∈ Finset.range n, (z * r^j)^k

theorem moment_formula {r : ℂ} {n : ℕ} (hr : IsPrimitiveRoot r n) (z : ℂ) (k : ℕ) :
    moment n k z r = if n ∣ k then n*z^k else 0 := by
  have e : moment n k z r = z^k * ∑ j ∈ Finset.range n, (r^k)^j := by
    unfold moment
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j k]
  rw [e]
  split
  · rename_i h
    simp [(hr.pow_eq_one_iff_dvd k).mpr h, mul_comm]
  · rename_i h
    have ne : r^k ≠ 1 := mt (hr.pow_eq_one_iff_dvd k).mp h
    have root : (r^k)^n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hr.pow_eq_one, one_pow]
    have hsum := geom_sum_mul (r^k) n
    rw [root, sub_self] at hsum
    rw [(mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr ne), mul_zero]

def total (k : ℕ) (a b c r s : ℂ) :=
  moment 12 k a r + moment 12 k b r + moment 8 k c s

variable {r s : ℂ}

theorem low_modes (hr : IsPrimitiveRoot r 12) (hs : IsPrimitiveRoot s 8)
    (a b c : ℂ) {k : ℕ} (hk : 0 < k) (hu : k < 8) : total k a b c r s = 0 := by
  have h : ¬12 ∣ k := fun h => by have := Nat.le_of_dvd hk h; omega
  have g : ¬8 ∣ k := fun h => by have := Nat.le_of_dvd hk h; omega
  simp [total, moment_formula hr, moment_formula hs, h, g]

theorem mode_eight (hr : IsPrimitiveRoot r 12) (hs : IsPrimitiveRoot s 8)
    (a b c : ℂ) : total 8 a b c r s = 8*c^8 := by
  norm_num [total, moment_formula hr, moment_formula hs]

theorem eighth_separates (hr : IsPrimitiveRoot r 12) (hs : IsPrimitiveRoot s 8)
    {w : ℂ} (hw : IsPrimitiveRoot w 6) (a b c : ℂ) (hc : c ≠ 0) (i j : ℕ)
    (hi : i < 3) (hj : j < 3)
    (eq : total 8 a b (c*w^i) r s = total 8 a b (c*w^j) r s) : i = j := by
  rw [mode_eight hr hs, mode_eight hr hs, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at eq
  have e := mul_left_cancel₀ (pow_ne_zero 8 hc)
    (mul_left_cancel₀ (by norm_num : (8:ℂ) ≠ 0) eq)
  rcases le_total i j with h|h
  · have u : w^((j-i)*8) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (i*8) (hw.ne_zero (by decide)))
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le h, mul_one, e]
    have := (hw.pow_eq_one_iff_dvd _).mp u
    omega
  · have u : w^((i-j)*8) = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero (j*8) (hw.ne_zero (by decide)))
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le h, mul_one, e]
    have := (hw.pow_eq_one_iff_dvd _).mp u
    omega

/-- The two coordinates of the eighth moment divided by 8. -/
def realPart (l m r : ℝ) := m - (l+r)/2
def imagPart (l r : ℝ) := Real.sqrt 3 * (r-l)/2

theorem recover_weights (l m r : ℝ) (h : l+m+r = 1) :
    m = (1 + 2 * realPart l m r)/3 ∧
    l = (1-m)/2 - imagPart l r / Real.sqrt 3 ∧
    r = (1-m)/2 + imagPart l r / Real.sqrt 3 := by
  have e : imagPart l r / Real.sqrt 3 = (r-l)/2 := by
    unfold imagPart
    field_simp
  rw [e]
  unfold realPart
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem equal_contributions :
    realPart (1/3) (1/3) (1/3) = 0 ∧ imagPart (1/3) (1/3) = 0 := by
  norm_num [realPart,imagPart]

end TriOctagon.SRGMarks
