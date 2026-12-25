module

public import TriOctagon.ABCDynamicBasis

/-! Derivative similarity between the native reflected quotient and the
scaled patch operator at an exchange root. The state derivative of the
residual is taken at fixed positive μ. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

variable {u : U} {μ : ℝ} {x : V} {D L : V →L[ℝ] V}

theorem multiplier_diff (hm : 0 < μ) (hn : 0 < ν x) (i : I) :
    DifferentiableAt ℝ (fun y => multiplierAt μ y i) x := by
  have ht : DifferentiableAt ℝ (t μ) x :=
    (t_smooth (s:=fun _ => μ) (v:=id) (p:=x)
      contDiffAt_const contDiffAt_id hn).differentiableAt (by simp)
  by_cases hi : i.val < 3
  · simpa only [multiplierAt,hi,ite_true] using ht
  · simp only [multiplierAt,hi,ite_false]
    exact ((ht.sqrt (div_pos hm hn).ne').pow 3).neg

theorem dynamic_column (hm : 0 < μ) (hn : 0 < ν x) (hz : residual u μ x = 0)
    (hd : HasFDerivAt (residual u μ) D x) (hl : HasFDerivAt (H u μ) L (chart u μ x))
    (v : V) (i : I) :
    L (fderiv ℝ (chart u μ) x v) i =
      fderiv ℝ (chart u μ) x v i + multiplierAt μ x i * D v i := by
  let path := fun s : ℝ => x+s • v
  have h0 : path 0 = x := by simp [path]
  have hp : HasDerivAt path v 0 := line_through x v
  have hc := (chart_diff u hm hn).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hy := hl.comp_hasDerivAt_of_eq 0 hc (by simp [h0])
  have hr := hd.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hf := (multiplier_diff hm hn i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hs := (hasDerivAt_pi.mp hc i).add (hf.mul (hasDerivAt_pi.mp hr i))
  simp only [Function.comp_apply,h0,hz,Pi.zero_apply,mul_zero,zero_add] at hs
  have hv : ContinuousAt (fun s => ν (path s)) 0 :=
    ((continuous_apply 4).continuousAt.comp hp.continuousAt).mul continuousAt_const
  apply (hasDerivAt_pi.mp hy i).unique
  apply hs.congr_of_eventuallyEq
  filter_upwards [hv.eventually (lt_mem_nhds (by simpa [h0] using hn : 0 < ν (path 0)))]
    with s hs'
  exact reflected_residual u hm hs' i

/-- The derivative of the native reflected quotient is conjugate to
the identity plus the corrected residual derivative. -/
theorem dynamic_similarity (hu : Host u) (hm : 0 < μ) (hn : 0 < ν x)
    (hz : residual u μ x = 0) (hd : HasFDerivAt (residual u μ) D x)
    (hl : HasFDerivAt (H u μ) L (chart u μ x)) :
    ∃ C : V ≃L[ℝ] V, ∀ v, L (C v) = C (v + correction u μ x (D v)) := by
  obtain ⟨C,hC⟩ := chart_isomorphism hu hm hn
  refine ⟨C,fun v => ?_⟩
  rw [hC,hC,map_add,correction_image hu hm hn]
  exact funext (dynamic_column hm hn hz hd hl v)

end TriOctagon.ABC
