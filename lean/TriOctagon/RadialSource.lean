module

public import TriOctagon.PosedSource
public import TriOctagon.Decay
public import TriOctagon.NewtonKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# GM02 §2.3. Smooth normalized radial sources and compact test flux

Radial symmetry alone implies that every tangential derivative vanishes.
The profile is exactly the one used for GM01 E1a.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.RadialSource

open Stores PosedSource Decay MeasureTheory MomentLaw Real Filter Topology

theorem radius_sq (u : V) : magnitude u ^ 2 = dot u u :=
  sq_sqrt (KernBound.positive u)

theorem radius_continuous : Continuous magnitude := by
  unfold magnitude dot
  fun_prop

theorem coord (u : V) (i : Fin 3) : |u i| ≤ magnitude u := by
  rw [← sq_le_sq₀ (abs_nonneg (u i)) (show 0 ≤ magnitude u from sqrt_nonneg _),radius_sq,sq_abs]
  unfold dot
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (u 0),sq_nonneg (u 1),sq_nonneg (u 2)]

theorem within_ball (x y : V) : magnitude x - magnitude y ≤ magnitude (x+y) := by
  by_cases hp : 0 < magnitude x
  · have hn := NewtonKernel.unit_sq hp
    have hu := NewtonKernel.project hn (x+y)
    have ht := NewtonKernel.project hn y
    have he : dot (Forces.unit x) x = magnitude x := by
      rw [Forces.unit,Forces.dot_scale,← radius_sq]
      field_simp
    rw [show dot (Forces.unit x) (x+y) =
        dot (Forces.unit x) x + dot (Forces.unit x) y by simp only [dot,Pi.add_apply]; ring,
      he] at hu
    linarith [(abs_le.mp hu).2,(abs_le.mp ht).1]
  · exact (sub_nonpos.mpr ((le_of_not_gt hp).trans (sqrt_nonneg _))).trans (sqrt_nonneg _)

theorem support {a : ℝ} {f : Scalar} (ha : 0 < a)
    (h : ∀ u, a < magnitude u → f u = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 a) ?_
  intro u hu
  apply h
  by_contra! hf
  apply hu
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg ha.le]
  exact fun i => (Real.norm_eq_abs _).trans_le ((coord u i).trans hf)

theorem compact_integrable {a : ℝ} {f : Scalar} (ha : 0 < a)
    (hc : ∀ u, magnitude u ≤ a → ContinuousAt f u)
    (hz : ∀ u, a < magnitude u → f u = 0) : Integrable f := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (support ha hz)
  apply continuous_iff_continuousAt.mpr
  intro u
  rcases le_or_gt (magnitude u) a with hu|hu
  · exact hc u hu
  · have he : f =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hu)]
        with v hv using hz v hv
    exact continuousAt_const.congr he.symm

theorem vanishes {f : Scalar} {a : ℝ} (i : Fin 3)
    (h : ∀ u, a < magnitude u → f u = 0) : Vanishes f (axis i) := by
  intro u
  have he (t : ℝ) (ht : a < |u i + t|) : f (u+t • axis i) = 0 := by
    apply h
    exact lt_of_lt_of_le (by simpa [axis] using ht) (coord _ i)
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-a-u i)] with t ht
    exact (he t (by linarith [neg_le_abs (u i+t)])).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (a-u i)] with t ht
    exact (he t (by linarith [le_abs_self (u i+t)])).symm

theorem coordinate_rate {f D : Scalar} {a : ℝ} (ha : 0 < a) (i : Fin 3)
    (h : ∀ u, a < magnitude u → f u = 0)
    (hz : ∀ u, a < magnitude u → D u = 0)
    (hc : ∀ u, magnitude u ≤ a → ContinuousAt D u)
    (hd : ∀ (x : V) (t : ℝ), magnitude (x+t • axis i) ≤ a →
      HasDerivAt (fun s : ℝ => f (x+s • axis i)) (D (x+t • axis i)) t) :
    (∫ x, D x) = 0 := by
  have hn : axis i ≠ 0 := by
    intro he
    have := congrFun he i
    simp [axis] at this
  refine flux_zero hn ?_ (compact_integrable ha hc hz) (vanishes i h)
  intro x t
  rcases le_or_gt (magnitude (x+t • axis i)) a with h₁|h₁
  · exact hd x t h₁
  · have hp : Continuous (fun s : ℝ => magnitude (x+s • axis i)) :=
      radius_continuous.comp (by fun_prop : Continuous (fun s : ℝ => x+s • axis i))
    rw [hz _ h₁]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds h₁)] with s hs using h _ hs

variable (P : Profile)

theorem outside (u : V) (hu : P.radius < magnitude u) : P.value u = 0 :=
  P.outside u (by rw [← radius_sq]; exact pow_lt_pow_left₀ hu P.positive.le (by decide))

theorem regular (u : V) : HasFDerivAt P.value (fderiv ℝ P.value u) u :=
  (P.smooth.differentiable (by simp) u).hasFDerivAt

theorem d_outside (u : V) (hu : P.radius < magnitude u) : fderiv ℝ P.value u = 0 := by
  have he : P.value =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [radius_continuous.continuousAt.eventually (lt_mem_nhds hu)]
      with v hv using outside P v hv
  rw [he.fderiv_eq]
  simp

theorem tangent {u v : V} (ht : dot u v = 0) : fderiv ℝ P.value u v = 0 := by
  have hd (w : V) :
      HasDerivAt (fun t : ℝ => P.value (u+t • w)) (fderiv ℝ P.value u w) 0 := by
    have hx : HasDerivAt (fun t : ℝ => u+t • w) w 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add u
    simpa [Function.comp_def] using (regular P _).comp_hasDerivAt _ hx
  have he : (fun t : ℝ => P.value (u+t • v)) = fun t : ℝ => P.value (u+t • (-v)) := by
    funext t
    apply P.radial
    simp only [dot,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul] at ht ⊢
    linear_combination 4*t*ht
  have hl := hd v
  rw [he] at hl
  have hr := hl.unique (hd (-v))
  rw [map_neg] at hr
  linarith

theorem product {g : Scalar} (hc : ∀ u, magnitude u ≤ P.radius → ContinuousAt g u) :
    Integrable (fun u => P.value u * g u) := by
  refine compact_integrable P.positive (fun u hu =>
    P.smooth.continuous.continuousAt.mul (hc u hu)) ?_
  exact fun u hu => by rw [outside P u hu,zero_mul]

end TriOctagon.RadialSource
