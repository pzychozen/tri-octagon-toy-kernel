module

public import TriOctagon.ExchangeWork
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Differentiability along a strongly continuous group from regular forcing. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OrbitSlope
open PeriodicExchange MeasureTheory Set Filter Topology Real Mild
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : ℝ → E ≃ₗᵢ[ℝ] E} {x y u v : E}

def Jet (S : ℝ → E ≃ₗᵢ[ℝ] E) (x u : E) :=
  HasDerivAt (fun t => S t x) u 0

theorem Jet.add (hx : Jet S x u) (hy : Jet S y v) : Jet S (x+y) (u+v) := by
  unfold Jet at *
  simp only [map_add]
  exact hx.add hy

theorem Jet.sub (hx : Jet S x u) (hy : Jet S y v) : Jet S (x-y) (u-v) := by
  unfold Jet at *
  simp only [map_sub]
  exact hx.sub hy

theorem Jet.scale (hx : Jet S x u) (r : ℝ) : Jet S (r • x) (r • u) := by
  unfold Jet at *
  simp only [map_smul]
  exact hx.const_smul r

theorem Jet.shift (hx : Jet S x u) (h : Free S) (s : ℝ) :
    HasDerivAt (fun t => S t x) (S s u) s := by
  have he := hx
  unfold Jet at he
  have ha := (S s).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 he
  rw [hasDerivAt_iff_tendsto_slope_zero] at ha ⊢
  simp only [Function.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,h.add,zero_add,add_zero] at ha
  exact ha

theorem Jet.skew (hx : Jet S x u) (h : Free S) : ⟪x,u⟫ = 0 := by
  unfold Jet at hx
  have he := hx.norm_sq
  simp only [LinearIsometryEquiv.norm_map,h.zero] at he
  linarith [he.unique (hasDerivAt_const 0 _)]

variable [CompleteSpace E] {B : E → E} {w : ℝ → E}

theorem state (h : Free S) (b : Port B) (hw : Trajectory S B x w) (hx : Jet S x 0)
    {D : E → E} (hc : Continuous D) (hd : ∀ z, Jet S (B z) (D z)) (t : ℝ) :
    ∃ u, Jet S (w t) u := by
  let F (a s : ℝ) := S (a+(t-s)) (B (w s))
  let G (a s : ℝ) := S (a+(t-s)) (D (w s))
  have hf (a : ℝ) : Continuous (F a) := h.joint.comp
    ((continuous_const.add (continuous_const.sub continuous_id)).prodMk (b.cont.comp hw.1))
  have hg (a : ℝ) : Continuous (G a) := h.joint.comp
    ((continuous_const.add (continuous_const.sub continuous_id)).prodMk (hc.comp hw.1))
  have hb (s a : ℝ) : HasDerivAt (fun a => F a s) (G a s) a := by
    simpa only [Function.comp_def,one_smul] using
      (((hd (w s)).shift h (a+(t-s))).scomp a ((hasDerivAt_id' a).add_const (t-s)))
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (x₀:=(0:ℝ)) (a:=0) (b:=t) (μ:=volume)
    (bound:=fun s => ‖D (w s)‖) univ_mem
    (Eventually.of_forall fun a => (hf a).aestronglyMeasurable)
    ((hf _).intervalIntegrable _ _) ((hg _).aestronglyMeasurable)
    (Eventually.of_forall fun s _ a _ => (S _).norm_map _ |>.le)
    ((hc.comp hw.1).norm.intervalIntegrable _ _)
    (Eventually.of_forall fun s _ a _ => hb s a)).2
  let r := ∫ s in (0:ℝ)..t, G 0 s
  refine ⟨0 + r,?_⟩
  have he : Jet S (S t x) 0 := by
    have h₀ := hx.shift h t
    rw [map_zero] at h₀
    unfold Jet
    rw [hasDerivAt_iff_tendsto_slope_zero] at h₀ ⊢
    simpa only [h.add,zero_add,add_comm t] using h₀
  rw [hw.2]
  refine he.add ?_
  unfold Jet
  simp only [F,← h.add] at hi

  convert hi using 1
  funext a
  exact ((S a).toLinearIsometry.intervalIntegral_comp_comm (fun s => S (t-s) (B (w s)))).symm

theorem strong (h : Free S) (b : Port B) (hw : Trajectory S B x w)
    (t : ℝ) (hu : Jet S (w t) u) :
    HasDerivAt w (u + B (w t)) t := by
  have he := derivative h b hw t
  rw [frame,h.add,add_neg_cancel,h.zero] at he
  rw [hasDerivAt_iff_tendsto_slope_zero] at he ⊢
  unfold Jet at hu
  rw [hasDerivAt_iff_tendsto_slope_zero] at hu
  have ht : Tendsto (fun r : ℝ => t+r) (𝓝[≠] 0) (𝓝 t) := by
    simpa using (tendsto_const_nhds (x:=t)).add (show Tendsto (fun z : ℝ => z) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  have hv := h.joint.continuousAt.tendsto.comp (ht.prodMk_nhds he)
  have hz := hu.add hv
  simp only [Function.comp_def,map_smul,map_sub,h.add,zero_add,h.zero,add_neg_cancel,
    show ∀ r:ℝ, t+r+ -t=r from fun r => by ring] at hz
  convert hz using 2

  simp only [← smul_add]
  abel_nf

end TriOctagon.OrbitSlope
