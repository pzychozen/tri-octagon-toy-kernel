module

public import TriOctagon.FrozenFields
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Total mass of the regularized Newton source in the coordinate volume. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonProof
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields RadialSource Real Set
open scoped ContDiff

def weight (r : ℝ) := 3 / (√(1+r^2))^5
def primitive (r : ℝ) := (r / √(1+r^2))^3
def Q (x : V) := weight (magnitude x)

theorem primitive_rate (r : ℝ) : HasDerivAt primitive (r^2 * weight r) r := by
  have h : 0 < 1 + r^2 := by positivity
  have hp := Real.sqrt_pos.mpr h
  have h' := (hasDerivAt_id' r)
  convert! (h'.div (((h'.pow 2).const_add 1).sqrt h.ne') hp.ne').pow 3 using 1
  unfold weight
  simp only [Pi.div_apply,Pi.pow_apply]
  push_cast
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => (√(1+(x⁻¹)^2))⁻¹^3) atTop (𝓝 1) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2 |>.const_add 1).sqrt.inv₀
      (by norm_num)).pow 3
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  unfold primitive
  congr 1
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [inv_pow,Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem radial_mass :
    IntegrableOn (fun r => r^2 * weight r) (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), r^2 * weight r) = 1 := by
  have hd (r : ℝ) (_ : r ∈ Ici (0:ℝ)) := primitive_rate r
  have hn (r : ℝ) (_ : r ∈ Ioi (0:ℝ)) : 0 ≤ r^2 * weight r := by unfold weight; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn primitive_limit,?_⟩
  simpa [primitive] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hn primitive_limit

theorem euclidean (x : V) : ‖WithLp.toLp 2 x‖ = magnitude x := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ magnitude x from sqrt_nonneg _),
    EuclideanSpace.norm_sq_eq, radius_sq]
  simp [Fin.sum_univ_succ,Real.norm_eq_abs,dot,sq,add_assoc]

theorem Q_mass : Integrable Q ∧ (∫ x, Q x) = 4*π := by
  let E := EuclideanSpace ℝ (Fin 3)
  have he : (fun x : E => weight ‖x‖) ∘ WithLp.toLp 2 = Q := by
    funext x
    exact congrArg weight (euclidean x)
  have m := PiLp.volume_preserving_toLp (Fin 3)
  have e := (MeasurableEquiv.toLp 2 V).measurableEmbedding
  rw [← he, m.integrable_comp_emb e,Function.comp_def, m.integral_comp e (fun x : E => weight ‖x‖),integrable_fun_norm_addHaar,
    integral_fun_norm_addHaar]
  have hd : Module.finrank ℝ (WithLp 2 (Fin 3 → ℝ)) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    simp
  simp only [hd,show 3-1 = (2:ℕ) by decide,smul_eq_mul,
    radial_mass.1,radial_mass.2, true_and,Measure.real,EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity),nsmul_eq_mul]
  push_cast
  ring

end TriOctagon.NewtonProof
