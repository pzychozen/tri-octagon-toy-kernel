module

public import TriOctagon.FlightMap

/-! Error certificate for the integer sine recurrence on [-1,1]. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Flight

set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

theorem scale_pos : (0:ℝ) < size := by unfold size; positivity
theorem cast_S : (S:ℝ) = size := by simp only [S,size,Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat]
theorem denominator (k : ℕ) : 0 < den k := by unfold den; positivity

def poly (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, k => 1 - x^2 / den k * poly x n (k+1)

def term (x : ℝ) (k : ℕ) :=
  (-1:ℝ)^k * x^(2*k+1) / ((2*k+1).factorial : ℝ)

theorem term_step (x : ℝ) (k : ℕ) :
    term x (k+1) = -(term x k * (x^2 / den k)) := by
  unfold term den
  rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
    pow_succ (-1:ℝ),pow_succ x,pow_succ x]
  push_cast
  field_simp
  ring

theorem formula (x : ℝ) (n k : ℕ) :
    term x k * poly x n k = ∑ j ∈ Finset.range (n+1), term x (k+j) := by
  induction n generalizing k with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,Finset.sum_range_succ']
    rw [show (∑ j ∈ Finset.range (n+1), term x (k+(j+1))) =
          ∑ j ∈ Finset.range (n+1), term x (k+1+j) by
          apply Finset.sum_congr rfl
          intro j _
          rw [show k + (j+1) = k+1+j by omega]]
    rw [Nat.add_zero,← ih (k+1),term_step]
    ring_nf

theorem floor_error (m d : ℕ) (hd : 0 < d) :
    |(m:ℝ) / d - ((m / d : ℕ):ℝ)| ≤ 1 := by
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  have e : (m:ℝ) = ((m%d:ℕ):ℝ) + d * ((m/d:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div m d).symm
  have lo := show 0 ≤ ((m%d:ℕ):ℝ) by positivity
  have hi := show ((m%d:ℕ):ℝ) < d by exact_mod_cast Nat.mod_lt m hd
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

theorem weight {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) : |x^2 / den k| ≤ 1 := by
  have hd : (1:ℝ) ≤ den k := by exact_mod_cast denominator k
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by linarith : (0:ℝ) < den k)]
  nlinarith [abs_le.mp hx]

theorem accuracy {x : ℝ} {a : ℕ} (hx : |x| ≤ 1)
    (ha : (a:ℝ) = x^2 * size^2) (n k : ℕ) :
    |(size:ℝ) * poly x n k - (horner a n k:ℝ)| ≤ n := by
  induction n generalizing k with
  | zero => simp [horner,poly]
  | succ n ih =>
    let t := horner a n (k+1)
    let d := size * size * den k
    have hd : 0 < d := Nat.mul_pos (Nat.mul_pos (by decide +kernel) (by decide +kernel))
      (denominator k)
    have ha' : a ≤ d := by
      have hb : (a:ℝ) ≤ (size:ℝ)*size := by
        rw [ha,← pow_two]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp hx])
      exact le_trans (by exact_mod_cast hb : a ≤ size * size)
        (Nat.le_mul_of_pos_right _ (denominator k))
    have hb : t ≤ size := by
      unfold t
      cases n <;> simp [horner]
    have hs : a*t/d ≤ size := Nat.div_le_of_le_mul
      (Nat.mul_le_mul ha' hb)
    have hr : |(x^2 / den k)*(t:ℝ) - ((a*t/d:ℕ):ℝ)| ≤ 1 := by
      have he : ((a*t:ℕ):ℝ)/d = (x^2/den k)*(t:ℝ) := by
        unfold d
        push_cast
        rw [ha]
        have h₀ := scale_pos
        have h₁ : (0:ℝ) < den k := by exact_mod_cast denominator k
        field_simp
      rw [← he]
      exact floor_error _ _ hd
    have ht := mul_le_mul (weight hx k) (ih (k+1)) (abs_nonneg _) (by norm_num)
    rw [← abs_mul,one_mul] at ht
    rw [poly,horner,Nat.cast_sub hs,Nat.cast_succ]
    change |(size:ℝ) * (1 - x^2/den k * poly x n (k+1)) -
      (size - ((a*t/d:ℕ):ℝ))| ≤ _
    change |(x^2/den k) * ((size:ℝ)*poly x n (k+1) - t)| ≤ _ at ht
    rw [abs_le] at ht hr ⊢
    constructor <;> linarith

end TriOctagon.Flight
