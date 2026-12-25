module

public import TriOctagon.ABCStable

/-! First-order change of coordinates at a positive ABC root. The correction
recovers the derivative of the reflected quotient from that of the divided
residual, in the same scaled variables used by the 128 patch checks. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

def correction (u : U) (μ : ℝ) (x w : V) : V := fun i =>
  if i.val < 3 then (w i + 2*t μ x*unscale x i*projection u w)/units i
  else if i = 3 then
    ((val u FlipJet.q₂ * w 3 - val u FlipJet.q₁ * w 4) +
       3*t μ x*unscale x 3*projection u w)/units 3
  else (2*μ*projection u w)/units 4

def multiplierAt (μ : ℝ) (x : V) (i : I) : ℝ :=
  if i.val < 3 then t μ x else -(Real.sqrt (t μ x)^3)

variable {u : U} {μ : ℝ} {x : V}

theorem nonsingular_factor (hm : 0 < μ) (hn : 0 < ν x) (i : I) :
    multiplierAt μ x i ≠ 0 := by
  have ht : 0 < t μ x := div_pos hm hn
  unfold multiplierAt
  split
  · exact ht.ne'
  · exact neg_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr ht).ne')

theorem reflected_residual (u : U) (hm : 0 < μ) (hn : 0 < ν x) (i : I) :
    H u μ (chart u μ x) i =
      chart u μ x i + multiplierAt μ x i * residual u μ x i := by
  have ht : 0 < t μ x := div_pos hm hn
  have hs := Real.sqrt_pos.mpr ht
  rw [residual,ite_eq_right hm.ne']
  fin_cases i <;> norm_num [H,ordinary,multiplierAt,reflect,Strip.reflectLin] <;>
    field_simp <;> ring

end TriOctagon.ABC
