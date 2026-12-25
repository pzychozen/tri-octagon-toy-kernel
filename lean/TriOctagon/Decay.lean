module

public import TriOctagon.Forces
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A boundary term for the GM01 field variations

Slicing along a coordinate line needs integrability of the derivative and
vanishing endpoint values of the flux. This also covers a monopole whose
potential times its gradient can decay as slowly as inverse distance cubed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Decay

open Stores MeasureTheory MeasureTheory.Measure Filter Topology

abbrev Plane := Fin 2 → ℝ
abbrev Scalar := V → ℝ

def Vanishes (F : Scalar) (v : V) : Prop :=
  ∀ x : V, Tendsto (fun t : ℝ => F (x + t • v)) atBot (𝓝 0) ∧
    Tendsto (fun t : ℝ => F (x + t • v)) atTop (𝓝 0)

private theorem aligned {v : V} (hv : v ≠ 0) :
    ∃ L : V ≃L[ℝ] (Plane × ℝ), L v = (0,1) := by
  have hd : Module.finrank ℝ V = Module.finrank ℝ (Plane × ℝ) := by
    simp [V,Plane]
  let L := ContinuousLinearEquiv.ofFinrankEq hd
  obtain ⟨M, hm⟩ : ∃ M : (Plane × ℝ) ≃L[ℝ] (Plane × ℝ), M (L v) = (0,1) := by
    apply SeparatingDual.exists_continuousLinearEquiv_apply_eq
    · simpa using hv
    · simp
  exact ⟨L.trans M,hm⟩

theorem flux_zero {v : V} (hv : v ≠ 0) {F D : Scalar}
    (hd : ∀ (x : V) (t : ℝ), HasDerivAt (fun s : ℝ => F (x + s • v)) (D (x + t • v)) t)
    (hi : Integrable D) (h : Vanishes F v) : (∫ x, D x) = 0 := by
  obtain ⟨L,hL⟩ := aligned hv
  let ν := Measure.map L volume
  let μ := (volume : Measure Plane).prod (volume : Measure ℝ)
  have hh : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have hm : Integrable (fun x => D (L.symm x)) ν := by
    simpa [ν,hh.integrable_map_iff, Function.comp_def] using hi
  have hm' : Integrable (fun x => D (L.symm x)) μ := by
    rw [isAddLeftInvariant_eq_smul μ ν]
    exact hm.smul_measure_nnreal
  have he (x : Plane) (t : ℝ) : L.symm (x,t) = L.symm (x,0) + t • v := by
    apply L.injective
    simp [hL]
  have h₀ : (∫ x, D (L.symm x) ∂μ) = 0 := by
    rw [integral_prod _ hm']
    apply integral_eq_zero_of_ae
    filter_upwards [hm'.prod_right_ae] with x hx
    have ht : (fun t => D (L.symm (x,t))) = (fun t : ℝ => D (L.symm (x,0) + t • v)) :=
      funext (fun t => congrArg D (he x t))
    rw [ht] at hx ⊢
    have hz := integral_of_hasDerivAt_of_tendsto (hd (L.symm (x,0))) hx
      (h (L.symm (x,0))).1 (h (L.symm (x,0))).2
    simpa using hz
  have hp : (volume : Measure V) = Measure.map L.symm ν := by
    simp [ν,Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
  have hc : IsClosedEmbedding L.symm := L.symm.toHomeomorph.isClosedEmbedding
  rw [hp,hc.integral_map,isAddLeftInvariant_eq_smul ν μ]
  simp [h₀]

def axis (i : Fin 3) : V := Pi.single i 1
def d (i : Fin 3) (f : Scalar) (x : V) := fderiv ℝ f x (axis i)

structure Test (f g : Scalar) (i : Fin 3) : Prop where
  left : Differentiable ℝ f
  right : Differentiable ℝ g
  leftInt : Integrable (fun x => d i f x * g x)
  rightInt : Integrable (fun x => f x * d i g x)
  boundary : Vanishes (fun x => f x * g x) (axis i)

theorem parts {f g : Scalar} {i : Fin 3} (h : Test f g i) :
    (∫ x, f x * d i g x) = -(∫ x, d i f x * g x) := by
  have hn : axis i ≠ 0 := by
    intro he
    have := congrFun he i
    simp [axis] at this
  have hd (x : V) (t : ℝ) :
      HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  have hz := flux_zero hn (fun x t =>
    (((h.left _).hasFDerivAt.comp_hasDerivAt t (hd x t)).mul
      ((h.right _).hasFDerivAt.comp_hasDerivAt t (hd x t))))
    (h.leftInt.add h.rightInt) h.boundary
  simp only [Pi.add_apply, integral_add h.leftInt h.rightInt] at hz
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hz)

end TriOctagon.Decay
