module
public import TriOctagon.ABCTail
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace TriOctagon.ABC
/-! Absolute tail estimates for the regularized phase functions and their
first derivatives. Bounds on the larger open interval (-2,2) justify
termwise differentiation even at the endpoints of the tested domain. -/

def major (n : ℕ) : ℝ := (n+1:ℝ) / (Nat.factorial (2*n+2) : ℝ)

theorem major_pos (n : ℕ) : 0 < major n :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem major_step (n : ℕ) : major (n+1) ≤ major n * (1/4) := by
  have h : (0:ℝ) < (Nat.factorial (2*n+2) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [major,major,show 2*(n+1)+2 = 2*n+2+1+1 by omega,
    Nat.factorial_succ (2*n+2+1),Nat.factorial_succ (2*n+2)]
  push_cast
  field_simp
  linarith only [show (0:ℝ) ≤ n by positivity, sq_nonneg (n:ℝ),
    show (0:ℝ) ≤ (n:ℝ)^3 by positivity]

theorem major_shift (k n : ℕ) : major (n+k) ≤ major k * (1/4)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,pow_succ,← mul_assoc]
    exact (major_step (n+k)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem major_sum : Summable major :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (major 0))
    (fun n => by simpa only [Real.norm_eq_abs,abs_of_pos (major_pos n),Nat.add_zero]
      using major_shift 0 n)

theorem major_tail {f : ℕ → ℝ} (hf : ∀ n, ‖f n‖ ≤ major n) :
    |(∑' n, f n) - ∑ n ∈ Finset.range 14, f n| ≤ 1/10^29 := by
  have hs := Summable.of_norm_bounded major_sum hf
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).mul_left (major 14)
  have hb (n : ℕ) : ‖f (n+14)‖ ≤ major 14 * (1/4)^n := (hf _).trans (major_shift 14 n)
  have hu : Summable fun n : ℕ => ‖f (n+14)‖ :=
    Summable.of_norm_bounded h (fun n => by rw [norm_norm]; exact hb n)
  rw [← hs.sum_add_tsum_nat_add 14,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum hb h).trans ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [major,Nat.factorial]

def powerTerm (s : Bool) (n : ℕ) (w : ℝ) : ℝ := tailCoeff s n * w^n
def powerSlope (s : Bool) (n : ℕ) (w : ℝ) : ℝ :=
  tailCoeff s n * (n * w^(n-1))

theorem powerDerivative (s : Bool) (n : ℕ) (w : ℝ) :
    HasDerivAt (powerTerm s n) (powerSlope s n w) w :=
  (hasDerivAt_pow n w).const_mul _

theorem coeff_bound (s : Bool) (n : ℕ) :
    |tailCoeff s n| ≤ 1 / (Nat.factorial (2*n+2) : ℝ) := by
  rw [tailCoeff,abs_div,abs_neg_one_pow,abs_of_nonneg (Nat.cast_nonneg _)]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_le.mpr (Nat.factorial_le (by cases s <;> simp)))

theorem power_bound (s : Bool) {w : ℝ} (hw : |w| ≤ 1) (n : ℕ) :
    ‖powerTerm s n w‖ ≤ major n := by
  rw [Real.norm_eq_abs,powerTerm,abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hw)).trans
    ((coeff_bound s n).trans (div_le_div_of_nonneg_right (by simp) (by positivity)))

theorem slope_bound (s : Bool) {w r : ℝ} (hr : 1 ≤ r) (hw : |w| ≤ r) (n : ℕ) :
    ‖powerSlope s n w‖ ≤ major n * r^n := by
  have hr₀ : (0:ℝ) ≤ r := le_trans zero_le_one hr
  have hp : |w|^(n-1) ≤ r^n := (pow_le_pow_left₀ (abs_nonneg _) hw _).trans
      (pow_le_pow_right₀ hr (Nat.sub_le _ _))
  rw [Real.norm_eq_abs,powerSlope,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_pow,← mul_assoc]
  refine mul_le_mul ?_ hp (by positivity) (major_pos _).le
  calc
    _ ≤ 1 / (Nat.factorial (2*n+2) : ℝ) * (n+1:ℝ) :=
      mul_le_mul (coeff_bound s n) (by simp) (by positivity) (by positivity)
    _ = _ := by unfold major; ring

theorem uniform_major (n : ℕ) : major n * 2^n ≤ major 0 * (1/2)^n := by
  have h := mul_le_mul_of_nonneg_right (major_shift 0 n) (by positivity : (0:ℝ) ≤ 2^n)
  rw [Nat.add_zero,mul_assoc,← mul_pow,show (1/4:ℝ) * 2 = 1/2 by norm_num] at h
  exact h

theorem tail_derivative (s : Bool) {w : ℝ} (hw : |w| ≤ 1) :
    HasDerivAt (tail s) (∑' n : ℕ, powerSlope s n w) w := by
  have hu := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (major 0)
  have ht : w ∈ Set.Ioo (-2:ℝ) 2 := by
    rw [Set.mem_Ioo,← abs_lt]
    exact hw.trans_lt (by norm_num)
  refine hasDerivAt_tsum_of_isPreconnected (g := powerTerm s) (g' := powerSlope s) hu
    isOpen_Ioo (convex_Ioo _ _).isPreconnected (fun n y _ => powerDerivative s n y)
    (fun n y hy => ?_) ht (Summable.of_norm_bounded major_sum (power_bound s hw)) ht
  exact (slope_bound s (by norm_num : (1:ℝ) ≤ 2) (abs_lt.mpr hy).le n).trans
    (uniform_major n)

theorem horner_value (s : Bool) (w : ℝ) (i n : ℕ) :
    (horner s w i n).1 = ∑ k ∈ Finset.range n, tailCoeff s (i+k) * w^k := by
  induction n generalizing i with
  | zero => simp [horner]
  | succ n ih =>
    simp only [horner]
    rw [Finset.sum_range_succ',ih,Finset.sum_mul,Nat.add_zero,pow_zero,mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show i+1+j = i+(j+1) by omega,pow_succ,mul_assoc]

theorem horner_derivative (s : Bool) (w : ℝ) (i n : ℕ) :
    HasDerivAt (fun z => (horner s z i n).1) (horner s w i n).2 w := by
  induction n generalizing i with
  | zero => simpa only [horner] using hasDerivAt_const w (0:ℝ)
  | succ n ih =>
    have h := ((ih (i+1)).mul (hasDerivAt_id' w)).add_const (tailCoeff s i)
    simpa only [horner,Pi.mul_apply,mul_one] using h

theorem horner_sum (s : Bool) (w : ℝ) (n : ℕ) :
    (horner s w 0 n).1 = ∑ j ∈ Finset.range n, powerTerm s j w := by
  simp only [horner_value,Nat.zero_add,powerTerm]

theorem horner_slope (s : Bool) (w : ℝ) (n : ℕ) :
    (horner s w 0 n).2 = ∑ j ∈ Finset.range n, powerSlope s j w := by
  have h := horner_derivative s w 0 n
  simp only [horner_sum] at h
  exact h.unique (HasDerivAt.fun_sum fun j _ => powerDerivative s j w)

theorem tail_bounds (s : Bool) {w : ℝ} (hw : |w| ≤ 1) :
    ∃ d, HasDerivAt (tail s) d w ∧ |tail s w - (horner s w 0 14).1| ≤ 1/10^29 ∧
      |d - (horner s w 0 14).2| ≤ 1/10^29 := by
  refine ⟨_,tail_derivative s hw,?_,?_⟩
  · rw [horner_sum]
    exact major_tail (f := fun n => powerTerm s n w) (power_bound s hw)
  · rw [horner_slope]
    apply major_tail
    intro n
    simpa only [one_pow,mul_one] using slope_bound s le_rfl hw n

end TriOctagon.ABC
