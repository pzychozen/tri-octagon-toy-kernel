module

public import TriOctagon.ABCChart

/-! Invert the oriented chart on its entire positive domain. The
recovered scale is the square of the critical projection. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip FlipArithmetic

def transverse (u : U) (z : V) := val u FlipJet.q₁ * z 4 - val u FlipJet.q₂ * z 3
def normalized (u : U) (μ : ℝ) (z : V) : V :=
  let a := projection u z
  ![z 0 / a^2,z 1 / a^2,z 2 / a^2,transverse u z / a^3,μ / a^2]

def inverse (u : U) (μ : ℝ) (z : V) : V := fun i => normalized u μ z i / units i

variable {u : U} {μ : ℝ} {x z : V}

theorem units_pos (i : I) : 0 < units i := by fin_cases i <;> norm_num [units,weight]

theorem unwrapped (u : U) (μ : ℝ) (z : V) (i : I) :
    unscale (inverse u μ z) i = normalized u μ z i :=
  div_mul_cancel₀ _ (units_pos i).ne'

theorem inverse_nu (u : U) (μ : ℝ) (z : V) :
    ν (inverse u μ z) = μ / projection u z ^ 2 := by rw [ν,unwrapped]; rfl

theorem chart_inverse (hu : Host u) (hm : 0 < μ) (ha : 0 < projection u z) :
    chart u μ (inverse u μ z) = z := by
  have ht : t μ (inverse u μ z) = projection u z ^ 2 := by
    rw [t,inverse_nu]
    field_simp
  have hh := (FlipJet.eigensystem hu).1
  funext i
  fin_cases i <;> norm_num [chart,unwrapped,ht,Real.sqrt_sq ha.le,normalized] <;> field_simp
  · unfold transverse projection
    linear_combination z 3 * hh
  · unfold transverse projection
    linear_combination z 4 * hh

theorem transverse_chart (hu : Host u) (μ : ℝ) (x : V) :
    transverse u (chart u μ x) = Real.sqrt (t μ x) * t μ x * unscale x 3 := by
  have he := (FlipJet.eigensystem hu).1
  norm_num [transverse,chart]
  linear_combination Real.sqrt (t μ x) * t μ x * unscale x 3 * he

theorem inverse_chart (hu : Host u) (hm : 0 < μ) (hn : 0 < ν x) :
    inverse u μ (chart u μ x) = x := by
  have ht : 0 < t μ x := div_pos hm hn
  have hs : 0 < Real.sqrt (t μ x) := Real.sqrt_pos.mpr ht
  have he : μ / t μ x = ν x := by rw [t]; field_simp
  funext i
  rw [inverse,div_eq_iff (units_pos i).ne']
  change normalized u μ (chart u μ x) i = unscale x i
  have ha : Real.sqrt (t μ x)^3 = Real.sqrt (t μ x) * t μ x := by
    rw [pow_succ,Real.sq_sqrt ht.le,mul_comm]
  unfold normalized
  simp only [projection_chart hu,transverse_chart hu,ha,Real.sq_sqrt ht.le,he]
  fin_cases i
  · exact mul_div_cancel_left₀ _ ht.ne'
  · exact mul_div_cancel_left₀ _ ht.ne'
  · exact mul_div_cancel_left₀ _ ht.ne'
  · exact mul_div_cancel_left₀ _ (mul_pos hs ht).ne'
  · rfl

end TriOctagon.ABC
