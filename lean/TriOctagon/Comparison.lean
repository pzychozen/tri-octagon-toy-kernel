module

public import TriOctagon.Profile

/-!
# TURN-03 amplitude estimates at the fixed PHASE tuple

A divided difference gives the paper's sup norm contraction factor on the
whole cube. The comparison estimate controls distance to the profile by the
aligned residual. Well ordering also gives a strict ordering of the profile.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Symmetry

theorem onsite_sharp (i : Site) {x y : ℝ} (hx : x ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hy : y ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    onsiteSlope i x y ≤ 8571/10000 - 1/30 := by
  have hk := (phaseWells_bounds i).2
  have hx' := hx.1
  have hy' := hy.1
  have hab := mul_le_mul hx' hy' (by norm_num) (by linarith)
  unfold onsiteSlope
  nlinarith

theorem aligned_contraction {x y : Site → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hy : ∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    ‖aligned x - aligned y‖ ≤ 8571/10000 * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have bound (j : Site) : |x j - y j| ≤ ‖x-y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
  have center : |onsiteSlope i (x i) (y i) * (x i - y i)| ≤
      (8571/10000 - 1/30) * ‖x-y‖ := by
    rw [abs_mul, abs_of_nonneg (onsite_bounds i (hx i) (hy i)).1]
    exact mul_le_mul (onsite_sharp i (hx i) (hy i)) (bound i) (abs_nonneg _) (by norm_num)
  have lo := abs_le.mp (bound (i-1))
  have hi := abs_le.mp (bound (i+1))
  have mid := abs_le.mp center
  rw [Pi.sub_apply, Real.norm_eq_abs, aligned_diff, abs_le]
  constructor <;> linarith only [lo, hi, mid]

theorem comparison {y r : Site → ℝ} (hy : ∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hr : ∀ i, r i ∈ Set.Icc (9/10 : ℝ) (11/10)) (hf : aligned r = r) :
    ‖y - r‖ ≤ 8 * ‖aligned y - y‖ := by
  have hc := aligned_contraction hy hr
  rw [hf] at hc
  have ht := norm_add_le (y - aligned y) (aligned y - r)
  rw [sub_add_sub_cancel, norm_sub_rev y (aligned y)] at ht
  linarith [norm_nonneg (aligned y - y)]

theorem profile_order {r : Site → ℝ} (hr : ∀ i, r i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hf : aligned r = r) {i j : Site} (hij : phaseWells i < phaseWells j) : r i < r j := by
  have sides (k : Site) : r (k-1) + r (k+1) = (∑ a, r a) - r k := by
    have h : (Finset.univ : Finset Site) = {k,k-1,k+1} := by revert k; decide
    have h₁ : k ∉ ({k-1,k+1} : Finset Site) := by revert k; decide
    have h₂ : k-1 ∉ ({k+1} : Finset Site) := by revert k; decide
    rw [h, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
    ring
  have hd : aligned r i - aligned r j =
      onsiteSlope i (r i) (r j) * (r i - r j) - (r i - r j)/60 -
      (phaseWells j - phaseWells i) * r j / 10 := by
    unfold aligned
    rw [sides i, sides j]
    unfold onsiteSlope coeff
    ring
  rw [hf] at hd
  by_contra! h
  have hw := mul_pos (sub_pos.mpr hij) (show 0 < r j by linarith [(hr j).1])
  have hs := mul_le_mul_of_nonneg_right (onsite_sharp i (hr i) (hr j)) (sub_nonneg.mpr h)
  linarith only [h, hw, hs, hd]

theorem profile_nonconstant {r : Site → ℝ} (hr : ∀ i, r i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hf : aligned r = r) : ¬ ∃ a : ℝ, ∀ i, r i = a := by
  rintro ⟨a, h⟩
  have h01 : r 0 < r 1 := profile_order hr hf (by norm_num [phaseWells])
  exact h01.ne ((h 0).trans (h 1).symm)

end TriOctagon.NPC
