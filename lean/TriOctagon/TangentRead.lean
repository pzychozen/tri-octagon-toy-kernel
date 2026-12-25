module

public import TriOctagon.TimeSlices
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.FinCases

/-! The four-component output at a unit carrier tangent. -/

@[expose] public section
noncomputable section
namespace TriOctagon.History
open MeasureTheory Filter
open scoped RealInnerProductSpace

abbrev Channels (n : ℕ) := EuclideanSpace ℝ (Fin n)

def tangentRead (v : Channels 3) : Channels 2 →ₗ[ℝ] Channels 4 where
  toFun q := !₂[q 0,q 1 * v 0,q 1 * v 1,q 1 * v 2]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [add_mul]
  map_smul' a q := by
    ext i
    fin_cases i <;> simp [mul_assoc]

def tangent (v : Channels 3) (h : ‖v‖ = 1) : Channels 2 →ₗᵢ[ℝ] Channels 4 where
  toLinearMap := tangentRead v
  norm_map' q := by
    have hs := EuclideanSpace.real_norm_sq_eq v
    simp [h,Fin.sum_univ_succ] at hs
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ,tangentRead]
    linear_combination -(q 1)^2 * hs

def transposeTangent (v : Channels 3) (z : Channels 4) : Channels 2 :=
  !₂[z 0,v 0*z 1+v 1*z 2+v 2*z 3]

theorem tangent_adjoint (v : Channels 3) (h : ‖v‖ = 1) (z : Channels 4) :
    ContinuousLinearMap.adjoint (tangent v h).toContinuousLinearMap z = transposeTangent v z := by
  apply ext_inner_left ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  simp [Fin.sum_univ_succ,tangent,tangentRead,transposeTangent]
  ring

theorem shifted_test (v : Channels 3) (h : ‖v‖ = 1) (T θ b : ℝ) (z : Time (Channels 4)) :
    ∀ᵐ u : ℝ, ContinuousLinearMap.adjoint (entry (tangent v h).toContinuousLinearMap T θ b) z u =
      (if u+θ ∈ Set.Icc 0 T then b • transposeTangent v (z (u+θ)) else 0) := by
  simpa only [tangent_adjoint] using future_value (tangent v h).toContinuousLinearMap T θ b z

end TriOctagon.History
