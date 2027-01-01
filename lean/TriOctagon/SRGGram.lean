module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel

/-!
# Real shift moments, a finite obstruction and prediction pivots

No hypothesis about the zeros of an L-function is used here. A shift
realization must supply the exact moments in a positive inner product.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGGram
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Gram (v : ℕ → E) (h : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, inner ℝ (v i) (v j) = h ((i-j)+(j-i))

def form (h : ℕ → ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, a i * a j * h ((i-j)+(j-i))

theorem orbit (U : E → E) (x : E) (isom : ∀ a b, inner ℝ (U a) (U b) = inner ℝ a b) :
    Gram (fun n => U^[n] x) (fun n => inner ℝ (U^[n] x) x) := by
  intro i
  induction i with
  | zero => intro j; simp [real_inner_comm x]
  | succ i ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      change inner ℝ (U^[i+1] x) (U^[j+1] x) = _
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', isom]
      simpa only [Nat.succ_sub_succ_eq_sub] using ih j

variable {v : ℕ → E} {h : ℕ → ℝ}

theorem identity (g : Gram v h) (n : ℕ) (a : ℕ → ℝ) :
    form h n a = ‖∑ i ∈ range n, a i • v i‖^2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, g i j]
  ring

theorem positive (g : Gram v h) (n : ℕ) (a : ℕ → ℝ) :
    0 ≤ form h n a := by rw [identity g]; exact sq_nonneg _

theorem diagonal (g : Gram v h) (n : ℕ) : ‖v n‖^2 = h 0 := by
  simpa [real_inner_self_eq_norm_sq] using g n n

theorem individual (g : Gram v h) (n : ℕ) : |h n| ≤ h 0 := by
  have k := norm_inner_le_norm (𝕜 := ℝ) (v n) (v 0)
  rw [g n 0, Nat.sub_zero, Nat.zero_sub, Nat.add_zero, Real.norm_eq_abs] at k
  nlinarith [sq_nonneg (‖v n‖-‖v 0‖), diagonal g n, diagonal g 0]

theorem return_lag (g : Gram v h) {n : ℕ} (r : v n = v 0) : h n = h 0 := by
  have b := g n 0
  rw [r, g 0 0] at b
  simpa using b.symm

theorem no_cyclic (g : Gram v h) (strict : |h 24| < h 0) : v 24 ≠ v 0 := by
  intro e
  rw [return_lag g e] at strict
  exact (not_lt.mpr (le_abs_self _)) strict

def second (x : ℕ → E) (k : ℕ) : E :=
  (x (k+2)-x (k+1)) - (x (k+1)-x k)

omit [InnerProductSpace ℝ E] in
theorem triangle (x : ℕ → E) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, second x (i+j)) =
      (x (n+n)-x n) - (x n-x 0) := by
  let d : ℕ → E := fun k => x (k+1)-x k
  have innerSum (i : ℕ) : (∑ j ∈ range n, second x (i+j)) = d (i+n)-d i := by
    simpa [second,d,Nat.add_assoc] using sum_range_sub (fun j => d (i+j)) n
  simp_rw [innerSum]
  rw [sum_sub_distrib]
  have t : (∑ i ∈ range n, d (i+n)) = x (n+n)-x n := by
    simpa [d, Nat.succ_add] using sum_range_sub (fun i => x (i+n)) n
  rw [t,show (∑ i ∈ range n, d i) = x n - x 0 from sum_range_sub x n]

omit [InnerProductSpace ℝ E] in
theorem triangle_bound {B : ℝ} {x : ℕ → E} (cap : ∀ i, ‖x i‖ ≤ B) (n : ℕ) :
    ‖∑ i ∈ range n, ∑ j ∈ range n, second x (i+j)‖ ≤ 4*B := by
  rw [triangle]
  apply le_trans (norm_sub_le _ _)
  linarith [norm_sub_le (x (n+n)) (x n), norm_sub_le (x n) (x 0),
    cap (n+n), cap n, cap 0]

theorem triangular_moment (x : ℕ → E) (g : Gram (second x) h) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, ∑ l ∈ range n,
      h ((i+j-(k+l))+(k+l-(i+j)))) =
    ‖∑ i ∈ range n, ∑ j ∈ range n, second x (i+j)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner]
  unfold Gram at g
  simp only [inner_sum, g]

/-- A scalar pivot is defined here only with a positive previous variance. -/
def pivot (v t c : ℝ) : ℝ := v * (1 - ((t-c)/v)^2)

theorem pivot_pos {v : ℝ} (hv : 0 < v) (t c : ℝ) :
    0 < pivot v t c ↔ c-v < t ∧ t < c+v := by
  unfold pivot
  rw [mul_pos_iff_of_pos_left hv, sub_pos, ← one_pow 2, sq_lt_sq, abs_one,
    abs_div, abs_of_pos hv, div_lt_iff₀ hv, one_mul, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem schur (v t c a b : ℝ) (hv : v ≠ 0) :
    v*a^2 + 2*(t-c)*a*b + v*b^2 =
      v*(a+((t-c)/v)*b)^2 + pivot v t c*b^2 := by
  unfold pivot
  field_simp
  ring

theorem width {v : ℝ} (hv : 0 < v) {x y c : ℝ}
    (p : 0 < pivot v x c) (q : 0 < pivot v y c) : |x-y| < 2*v := by
  rw [pivot_pos hv] at p q
  rw [abs_lt]
  constructor <;> linarith


theorem triangle_cost {x : ℕ → E} {B : ℝ}
    (g : Gram (second x) h) (cap : ∀ i, ‖x i‖ ≤ B)
    (lower : 20748683 / 100 <
      ∑ i ∈ range 33, ∑ j ∈ range 33, ∑ k ∈ range 33, ∑ l ∈ range 33,
        h ((i+j-(k+l))+(k+l-(i+j)))) :
    11387 / 100 < B := by
  rw [triangular_moment x g] at lower
  have upper := triangle_bound cap 33
  by_contra! small
  have pos := norm_nonneg (∑ i ∈ range 33, ∑ j ∈ range 33, second x (i+j))
  nlinarith

theorem perturbed {v : ℝ} (hv : 0 < v) (small : 2*v < 1 / 10^184)
    {x c : ℝ} (ok : 0 < pivot v x c) : pivot v (x + 1 / 10^184) c < 0 := by
  have hx := (pivot_pos hv x c).mp ok
  have hr : 1 < (x+1/10^184-c)/v := (lt_div_iff₀ hv).mpr (by linarith)
  exact mul_neg_of_pos_of_neg hv (by nlinarith)

end TriOctagon.SRGGram
