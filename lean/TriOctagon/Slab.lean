module

public import TriOctagon.WeakWork
public import TriOctagon.Mild
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Legitimate work for Bochner-integrable forcing in the co-moving energy space. -/
@[expose] public section
namespace TriOctagon.Slab
open MeasureTheory Set Filter
open scoped Interval RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : ℝ → E} {a b : ℝ}

def path (x : E) (f : ℝ → E) (a t : ℝ) := x + ∫ s in a..t, f s

theorem path_ac (x : E) (h : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (path x f a) a b := by
  have hm := h.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  unfold AbsolutelyContinuousOnInterval at hm ⊢
  apply squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hm
  rw [eventually_inf_principal]
  filter_upwards with (n,I) hI
  apply Finset.sum_le_sum
  intro i hi
  simp only [AbsolutelyContinuousOnInterval.disjWithin,mem_ofPred_eq] at hI
  have hs := hI.1 i hi
  have hl := h.mono_set (uIcc_subset_uIcc left_mem_uIcc hs.1)
  have hr := h.mono_set (uIcc_subset_uIcc left_mem_uIcc hs.2)
  rw [path,path,dist_add_left,dist_eq_norm,Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hl hr,
    intervalIntegral.integral_interval_sub_left hl.norm hr.norm]
  exact intervalIntegral.norm_integral_le_abs_of_norm_le
    (Eventually.of_forall fun _ => le_rfl) (h.norm.mono_set (uIcc_subset_uIcc hs.2 hs.1))

theorem squared_ac (x : E) (h : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun t => ‖path x f a t‖^2) a b := by
  simpa only [real_inner_self_eq_norm_sq] using WeakWork.ac_inner (path_ac x h) (path_ac x h)

variable [CompleteSpace E]

theorem work (x : E) (h : IntervalIntegrable f volume a b) :
    ‖path x f a b‖^2 - ‖x‖^2 = ∫ t in a..b, 2*⟪path x f a t,f t⟫ := by
  have hw := (squared_ac x h).integral_deriv_eq_sub
  rw [show path x f a a = x by simp [path] ] at hw
  rw [← hw]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [h.ae_hasDerivAt_integral] with t ht hu
  exact ((ht (uIoc_subset_uIcc hu) a left_mem_uIcc).const_add x).norm_sq.deriv

theorem incoming (x : E) (h : IntervalIntegrable f volume a b) (hab : a ≤ b)
    {j : ℝ → ℝ} (hj : IntervalIntegrable j volume a b)
    (hp : ∀ᵐ t, t ∈ Icc a b → 2*⟪path x f a t,f t⟫ ≤ j t) :
    ‖path x f a b‖^2 ≤ ‖x‖^2 + ∫ t in a..b, j t := by
  have hw := (squared_ac x h).integral_deriv_eq_sub
  rw [show path x f a a = x by simp [path] ] at hw
  rw [add_comm,← sub_le_iff_le_add,← hw]
  apply intervalIntegral.integral_mono_ae_restrict hab (squared_ac x h).intervalIntegrable_deriv hj
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [h.ae_hasDerivAt_integral,hp] with t ht he hu
  have h₁ := (ht (by rwa [uIcc_of_le hab]) a left_mem_uIcc).const_add x
  exact h₁.norm_sq.deriv.le.trans (he hu)

end
end TriOctagon.Slab
