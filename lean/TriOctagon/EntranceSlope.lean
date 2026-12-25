module

public import TriOctagon.EntranceBox
public import Mathlib.Analysis.Calculus.Deriv.AffineMap

/-! Coordinate mean-value bounds on the verified terminal ball, valid for
the whole segment between the trial point and the fixed point. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EntranceBox
open Strip StripGraph StripNewton StripCase StripEndpoint Alternating Matrix

def integerRow (i : Fin 5) : ℤ := sum5 (fun j => magnitude (D i j) * weights j) (· + ·)

theorem checked : ∀ i : Fin 5, 40 * integerRow i ≤ 39 * weights i * T := by
  decide +kernel

variable {z x : V} {r : ℝ} {d : M} {p : Model}

theorem weighted (hd : Held D T d) (i : Fin 5) :
    ∑ j, |d i j| * wt j ≤ wt i * rate := by
  have ht : (0:ℝ) < T := by norm_num [T]
  apply le_of_mul_le_mul_right _ ht
  rw [Finset.sum_mul]
  have hw (j : Fin 5) :
      |d i j| * wt j * T ≤ ((magnitude (D i j) * weights j : ℤ):ℝ) := by
    rw [mul_right_comm,Int.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (bounds j).1.le
    rw [← abs_of_pos ht,← abs_mul,magnitude,Int.cast_max,Int.cast_neg,abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using (hd i j).1),
      (hd i j).2.trans (le_max_right _ _)⟩
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hw j)).trans
  have h : 40 * (integerRow i:ℝ) ≤ 39 * wt i * T := by
    unfold wt
    exact_mod_cast checked i
  have hl : (integerRow i:ℝ) ≤ wt i * rate * T := by unfold rate; linarith only [h]
  simpa [integerRow,sum5,Fin.sum_univ_succ] using hl

theorem pointwise (hd : Held D T d) (i : Fin 5) (h : Near z x r) (hr : 0 ≤ r) :
    |(d *ᵥ (x-z)) i| ≤ wt i * (rate*r) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted hd i) hr)
  rw [Matrix.mulVec,dotProduct,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => by
    rw [abs_mul,Pi.sub_apply,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem along (hp : Parameters p) (hx : x ∈ domain) (hz : z ∈ domain)
    (h : Near z x r) (hr : 0 ≤ r) :
    Near (BranchChart.q p z) (BranchChart.q p x) (rate*r) := by
  intro i
  let q := BranchChart.q p
  let g := fun t : ℝ => AffineMap.lineMap z x t
  let f := fun t => q (g t) i
  have hm (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ y : ℝ, HasDerivAt f y t ∧ ‖y‖ ≤ wt i * (rate*r) := by
    have hg : g t ∈ domain := (convex_closedBall c r₀).lineMap_mem hz hx ht
    obtain ⟨d,hd,hb⟩ := (hp.fullInput hg).derivative_box
    have ht' : HasDerivAt g (x-z) t := AffineMap.hasDerivAt_lineMap
    refine ⟨(d *ᵥ (x-z)) i,?_,?_⟩
    · exact ((hasFDerivAt_apply i (q (g t)) (𝕜:=ℝ)).comp _ hd).comp_hasDerivAt t ht'
    · rw [Real.norm_eq_abs]; exact pointwise hb i h hr
  have hk (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt f (deriv f t) t ∧ ‖deriv f t‖ ≤ wt i * (rate*r) := by
    obtain ⟨y,hy,hs⟩ := hm t ht
    rw [hy.deriv]; exact ⟨hy,hs⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=f) (f':=deriv f)
    (C:=wt i * (rate*r)) (fun t ht => (hk t ht).1.hasDerivWithinAt)
    (fun t ht => (hk t ⟨ht.1,ht.2.le⟩).2)
  simpa [f,g,q,Real.norm_eq_abs] using he

theorem Near.turn (h : Near z x r) : Near (reflect z) (reflect x) r := by
  intro i
  simp only [BranchChart.reflect_coord]
  split
  · exact h i
  · rw [neg_sub_neg,abs_sub_comm]
    exact h i

def step (p : Model) (x : V) := reflect (BranchChart.q p x)

theorem shrink (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (h : Near z x r) (hr : 0 ≤ r) (hs : r ≤ radius) : Near z (step p x) (rate*r) := by
  have hh := (along hp ((h.mono hs).mem ht) hz h hr).turn
  rwa [he,involution] at hh

theorem last_update (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z) (hx : X300 x) :
    Near z (BranchChart.q p x) (rate*radius) ∧ Up (BranchChart.q p x) := by
  have hh := shrink hp ht hz he (start ht hx) rad_pos.le le_rfl
  rw [step,BranchChart.equivariant,involution] at hh
  exact ⟨hh,(hh.mono (mul_le_of_le_one_left rad_pos.le rate_bound.2.le)).up ht⟩

end TriOctagon.EntranceBox
