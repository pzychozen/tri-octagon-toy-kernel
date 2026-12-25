module

public import TriOctagon.FrozenFields
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Local integrability and differentiation of the Newton potential. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonProof
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields RadialSource Real Set
open scoped ContDiff

theorem sup_le (x : V) : ‖x‖ ≤ magnitude x := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ magnitude x from sqrt_nonneg _)]
  exact fun i => (Real.norm_eq_abs _).trans_le (coord x i)

theorem kernel_local : LocallyIntegrable RadialMean.K volume := by
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  refine locallyIntegrable_of_norm_le_rpow (by rw [hdim]; decide) (C:=1) (α:=1)
    (by rw [hdim]; norm_num) ?_ ?_
  · filter_upwards [show ∀ᵐ x : V, x ≠ 0 from compl_mem_ae_iff.mpr
      (measure_singleton (μ:=volume) (0:V))] with x hx
    rw [RadialMean.K, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (show 0 ≤ magnitude x from sqrt_nonneg _)),
      Real.rpow_neg (norm_nonneg _),Real.rpow_one,one_mul]
    exact one_div_le_one_div_of_le (norm_pos_iff.mpr hx) (sup_le x) |>.trans_eq (one_div _)
  · exact (measurable_const.div radius_continuous.measurable).aestronglyMeasurable

theorem existsIntegral (f : Scalar) (hf : cloud f) (x : V) :
    Integrable (fun u => f u * RadialMean.K (x-u)) :=
  hf.2.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hf.1.continuous kernel_local x

theorem smooth (f : Scalar) (hf : cloud f) : ContDiff ℝ ∞ (N f) :=
  hf.2.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hf.1 kernel_local

theorem derivative (f : Scalar) (hf : cloud f) (i : Fin 3) :
    d i (N f) = N (d i f) := by
  funext x
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hf.2.hasFDerivAt_convolution_left L (hf.1.of_le (by simp)) kernel_local x
  have hi := (hf.2.fderiv ℝ).convolutionExists_left (L.precompL V)
    (hf.1.continuous_fderiv (by simp)) kernel_local x
  change fderiv ℝ (convolution f RadialMean.K L volume) x (axis i) = _
  rw [h.fderiv,convolution,ContinuousLinearMap.integral_apply hi]
  rfl

theorem lap_cloud {f : Scalar} (hf : cloud f) : cloud (lap f) := by
  have h (i : Fin 3) := d_cloud (d_cloud hf i) i
  exact ⟨((h 0).1.add (h 1).1).add (h 2).1, ((h 0).2.add (h 1).2).add (h 2).2⟩

theorem lap_move {f : Scalar} (hf : cloud f) (x : V) : lap (N f) x = N (lap f) x := by
  have h (i : Fin 3) := existsIntegral _ (d_cloud (d_cloud hf i) i) x
  simp only [lap,derivative f hf,derivative _ (d_cloud hf _),N,add_mul]
  rw [← integral_add (h 0) (h 1)]
  exact (integral_add ((h 0).add (h 1)) (h 2)).symm

end TriOctagon.NewtonProof
