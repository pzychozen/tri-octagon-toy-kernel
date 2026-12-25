module

public import TriOctagon.ABCMetric

/-! The uniform test matrix has a strictly contracting weighted row sum.
The actual derivative interpolates its last row with the identity. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.MetricTest
open Boxes BranchPatches FlipArithmetic
open Strip (V M)

def width (i : I) : ℝ := widths i
theorem pos (i : I) : 0 < width i := widths_pos i

variable {u : U} {μ : ℝ} {x : V} {d : M} {l : ℕ}

theorem row_bound (hu : Host u) (fx : FlipJet.Mu u u = u)
    (ht : μ ∈ interval l) (hx : x ∈ domain (record l))
    (hd : Strip.Held (record l).J scale d) (hc : ok l = true) (i : I) :
    ∑ j, |matrix u μ x d i j| * width j ≤ 1999/2000 * width i := by
  have hb := (of_decide_eq_true hc).2 i
  have he : 2000 * (∑ j, (cap (image l i j) : ℝ) * width j) ≤ 1999 * S * width i := by
    have hh : 2000 * (rows l i : ℝ) ≤ 1999 * S * width i := by
      unfold width
      exact_mod_cast hb
    simpa [Fin.sum_univ_succ,rows,Strip.sum5,width] using hh
  have ha : (∑ j, |matrix u μ x d i j| * width j)*S ≤ ∑ j, (cap (image l i j) : ℝ) * width j := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (pos j).le
    rw [← abs_of_pos Boxes.positive,← abs_mul,cap,Int.cast_max,Int.cast_neg,abs_le]
    have hi := image_bound hu fx ht hx hd hc i j
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using hi.1),hi.2.trans (le_max_right _ _)⟩
  apply (mul_le_mul_iff_left₀ Boxes.positive).mp
  linarith only [he,ha]

def mix (μ : ℝ) (i : I) := if i = 4 then 100*μ else 1

theorem blend (hm : μ ∈ positive) (i : I) :
    0 ≤ 1 - mix μ i ∧ 100*μ ≤ mix μ i ∧ 0 ≤ mix μ i := by
  unfold mix
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith [hm.1,hm.2]

theorem action (u : U) (μ : ℝ) (x : V) (d : M) (i j : I) :
    let v : V := Pi.single j 1
    v i + correction u μ x (Strip.derivative d v) i =
      (1-mix μ i)*(delta i j:ℝ) + mix μ i*matrix u μ x d i j := by
  have h : Strip.derivative d (Pi.single j 1) = fun k => d k j := by
    change Matrix.mulVec d _ = _
    funext k
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  have ha : (Pi.single j (1:ℝ) : V) i = (delta i j:ℝ) := by
    simp [Pi.single_apply,delta]
  dsimp only
  rw [h,ha]
  fin_cases i <;> norm_num [correction,mix,matrix,adjusted]
  ring

theorem rows_actual (hu : Host u) (fx : FlipJet.Mu u u = u)
    (ht : μ ∈ interval l) (hm : μ ∈ positive) (hx : x ∈ domain (record l))
    (hd : Strip.Held (record l).J scale d) (hc : ok l = true) (i : I) :
    ∑ j : I, |(Pi.single j (1:ℝ) : V) i +
      correction u μ x (Strip.derivative d (Pi.single j 1)) i| * width j ≤
      (1-μ/20)*width i := by
  obtain ⟨ha,hb,hq⟩ := blend hm i
  have e : ∑ j, |(delta i j:ℝ)| * width j = width i := by simp [delta,apply_ite abs]
  apply le_trans (b := ∑ j, ((1-mix μ i)*(|(delta i j:ℝ)| * width j) +
    mix μ i*(|matrix u μ x d i j| * width j)))
  · apply Finset.sum_le_sum
    intro j _
    rw [action,← mul_assoc,← mul_assoc,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (pos j).le
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hq]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,e]
  linarith only [mul_le_mul_of_nonneg_left (row_bound hu fx ht hx hd hc i) hq,
    mul_le_mul_of_nonneg_right hb (pos i).le]

end TriOctagon.ABC.MetricTest
