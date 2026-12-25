module

public import TriOctagon.ABCDynamicLine

/-! The differential of the positive chart is nonsingular. Its action on
the five correction directions exactly removes the residual scales. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

variable {u : U} {μ : ℝ} {x : V}

theorem correction_path (hu : Host u) (hm : 0 < μ) (hn : 0 < ν x) (w : V) :
    HasDerivAt (fun s : ℝ => chart u μ (x+s • correction u μ x w))
      (fun i => multiplierAt μ x i * w i) 0 := by
  have ha := root_line u hm hn w
  have hy := transverse_line u μ hn w
  have ht : 0 < t μ x := div_pos hm hn
  have hs : Real.sqrt (t μ x)^3 = Real.sqrt (t μ x)*t μ x := by
    rw [pow_succ,Real.sq_sqrt ht.le,mul_comm]
  have he := (FlipJet.eigensystem hu).1
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact real_line u μ hn w 0 (by decide)
  · exact real_line u μ hn w 1 (by decide)
  · exact real_line u μ hn w 2 (by decide)
  · have h := ha.mul ((hasDerivAt_const (0:ℝ) (val u FlipJet.q₁)).sub
      (hy.mul_const (val u FlipJet.q₂)))
    simp only [zero_smul,add_zero,Pi.sub_apply] at h
    convert h using 1
    · rfl
    change -(Real.sqrt (t μ x)^3) * w 3 = _
    rw [hs]
    unfold projection transverse
    linear_combination Real.sqrt (t μ x)*t μ x*w 3 * he
  · have h := ha.mul ((hasDerivAt_const (0:ℝ) (val u FlipJet.q₂)).add
      (hy.mul_const (val u FlipJet.q₁)))
    simp only [zero_smul,add_zero,Pi.add_apply] at h
    convert h using 1
    · rfl
    change -(Real.sqrt (t μ x)^3) * w 4 = _
    rw [hs]
    unfold projection transverse
    linear_combination Real.sqrt (t μ x)*t μ x*w 4 * he

theorem correction_image (hu : Host u) (hm : 0 < μ) (hn : 0 < ν x) (w : V) :
    fderiv ℝ (chart u μ) x (correction u μ x w) = fun i => multiplierAt μ x i * w i := by
  have h := (chart_diff u hm hn).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_through x (correction u μ x w)) (by simp)
  exact h.unique (correction_path hu hm hn w)

theorem chart_isomorphism (hu : Host u) (hm : 0 < μ) (hn : 0 < ν x) :
    ∃ C : V ≃L[ℝ] V, ∀ v, C v = fderiv ℝ (chart u μ) x v := by
  let C := fderiv ℝ (chart u μ) x
  have hs : Function.Surjective C.toLinearMap := by
    intro y
    let w : V := fun i => y i / multiplierAt μ x i
    refine ⟨correction u μ x w,?_⟩
    change fderiv ℝ (chart u μ) x _ = _
    rw [correction_image hu hm hn]
    exact funext (fun i => mul_div_cancel₀ _ (nonsingular_factor hm hn i))
  exact ⟨(LinearEquiv.ofBijective C.toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩).toContinuousLinearEquiv,fun _ => rfl⟩

end TriOctagon.ABC
