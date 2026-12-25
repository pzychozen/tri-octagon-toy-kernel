module

public import TriOctagon.Floquet
public import TriOctagon.NeutralDecay
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Independent exact witnesses for the two logical distinctions in Paper A §7.2.
The nilpotent operator is illustrative and is not the measured period-two product. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TransientWitness
open Filter Topology Native NeutralDecay

abbrev Plane := EuclideanSpace ℂ (Fin 2)

def shear : Plane →L[ℂ] Plane :=
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 (2:ℂ))

theorem nilpotent : shear^2 = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp [pow_two,mul_apply_eq_comp,shear,EuclideanSpace.single]

theorem grows :
    (spectralRadius ℂ shear).toReal = 0 ∧ 1 < ‖shear‖ := by
  refine ⟨(Floquet.complex_radius shear).symm.trans (Floquet.square_zero_radius nilpotent),?_⟩
  have hh := shear.le_opNorm (EuclideanSpace.single 1 1)
  have hu : ‖(EuclideanSpace.single 1 1 : Plane)‖ = 1 := by
    simp [EuclideanSpace.single]
  have ht : ‖shear (EuclideanSpace.single 1 1)‖ = 2 := by
    simp [shear,EuclideanSpace.single]
  rw [hu,ht,mul_one] at hh
  linarith

/-- Setting ε to zero as well leaves every point fixed while the same
identity derivative holds. At positive ε the zero well attracts. -/
theorem neutral_comparison {m : ℕ} [NeZero m] {ε : ℝ} (hε : 0 < ε)
    {x : State m} (hx : x ≠ 0) (hs : ∀ i, ε*‖x i‖^2 < 1) :
    fderiv ℝ (branch ε : State m → State m) 0 = fderiv ℝ (branch 0 : State m → State m) 0 ∧
    Tendsto (fun n : ℕ => (branch ε)^[n] x) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ => (branch 0)^[n] x) atTop (𝓝 0) := by
  refine ⟨(derivative ε).fderiv.trans (derivative 0).fderiv.symm,attraction hε hs,?_⟩
  have hid : (branch 0 : State m → State m) = id := by funext y i; simp [branch_apply]
  rw [hid]
  intro h
  exact hx (by simpa using h)

end TriOctagon.TransientWitness
