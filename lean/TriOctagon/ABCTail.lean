module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Dividing the even cosine and sinc series by the squared kick after
subtracting their constant terms avoids division by zero at onset. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC

def tailCoeff (s : Bool) (i : ℕ) : ℝ :=
  (-1:ℝ)^(i+1) / (Nat.factorial (2*i + if s then 3 else 2) : ℝ)

def tail (s : Bool) (w : ℝ) : ℝ := ∑' i : ℕ, tailCoeff s i * w^i

/-- Horner evaluation of the next n coefficients and its derivative. -/
def horner (s : Bool) (w : ℝ) : ℕ → ℕ → ℝ × ℝ
  | _, 0 => (0,0)
  | i, n+1 =>
    let z := horner s w (i+1) n
    (z.1*w + tailCoeff s i, z.2*w + z.1)

theorem cos_tail (a : ℝ) : Real.cos a = 1 + a^2 * tail false (a^2) := by
  rw [Real.cos_eq_tsum, (Real.hasSum_cos a).summable.tsum_eq_zero_add, tail, ← tsum_mul_left]
  simp only [mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one]
  congr 1
  apply tsum_congr
  intro n
  simp only [tailCoeff,Bool.false_eq_true,ite_false,show 2*(n+1) = 2*n+2 by omega]
  ring

theorem sin_tail (a : ℝ) : Real.sin a = a * (1 + a^2 * tail true (a^2)) := by
  rw [Real.sin_eq_tsum, (Real.hasSum_sin a).summable.tsum_eq_zero_add,
    tail,mul_add,← mul_assoc,← tsum_mul_left]
  simp only [mul_zero,zero_add,pow_zero,pow_one,Nat.factorial_one,Nat.cast_one,mul_one,
    one_mul,div_one]
  congr 1
  apply tsum_congr
  intro n
  simp only [tailCoeff,ite_true,show 2*(n+1)+1 = 2*n+3 by omega]
  ring

end TriOctagon.ABC
