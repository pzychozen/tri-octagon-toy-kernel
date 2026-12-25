module

public import TriOctagon.M2Series
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! An analytic germ with a bounded nth-order remainder has an analytic
factor after exact division. Apply this to the native projected term. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open Filter Topology

variable {F : ℝ → ℝ} {C a b : ℝ}

theorem analytic_factor (n : ℕ) (hf : AnalyticAt ℝ F 0)
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), |F t| ≤ C * |t|^n) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧ ∀ t, F t = t^n * G t := by
  induction n generalizing F with
  | zero => exact ⟨F,hf,by simp⟩
  | succ n ih =>
    have h0 : F 0 = 0 := by
      have hL : Tendsto (fun t : ℝ => C*|t|^(n+1)) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.pow
          (n+1)).const_mul C).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
      have hz : Tendsto F (𝓝[≠] 0) (𝓝 0) := squeeze_zero_norm' (by simpa using hb) hL
      exact tendsto_nhds_unique (hf.continuousAt.continuousWithinAt.tendsto) hz
    have hD (t : ℝ) : F t = t * dslope F 0 t := by
      simpa [h0] using (sub_smul_dslope F 0 t).symm
    have hB : ∀ᶠ t in 𝓝[≠] (0:ℝ), |dslope F 0 t| ≤ C * |t|^n := by
      filter_upwards [hb,self_mem_nhdsWithin] with t ht hp
      have he : 0 < |t| := abs_pos.mpr hp
      rw [hD,abs_mul,pow_succ,mul_comm |t| |dslope F 0 t|,← mul_assoc] at ht
      exact le_of_mul_le_mul_right ht he
    obtain ⟨G,hG,hE⟩ := ih (hf.dslope 0) hB
    refine ⟨G,hG,fun t => ?_⟩
    rw [hD,hE,pow_succ]
    ring

theorem O3.analytic (h : O3 F a b) (hf : AnalyticAt ℝ F 0) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G 0 ∧
      (∀ t, F t = a*t + b*t^3 + t^5*G t) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (a + 3*b*t^2 + t^4*(5*G t + t*deriv G t)) t := by
  obtain ⟨C,hC⟩ := h.remainder
  have ha : AnalyticAt ℝ (fun t => F t - (a*t + b*t^3)) 0 :=
    hf.sub ((analyticAt_const.mul analyticAt_id).add (analyticAt_const.mul (analyticAt_id.pow 3)))
  obtain ⟨G,hG,hE⟩ := analytic_factor 5 ha (hC.filter_mono nhdsWithin_le_nhds)
  have he (t : ℝ) : F t = a*t + b*t^3 + t^5*G t := (sub_eq_iff_eq_add'.mp (hE t))
  refine ⟨G,hG,he,?_⟩
  filter_upwards [hG.eventually_analyticAt] with t ht
  have hd := hasDerivAt_id' t
  have hu := ((hd.const_mul a).add ((hd.pow 3).const_mul b)).add
    ((hd.pow 5).mul ht.differentiableAt.hasDerivAt)
  rw [show F = (fun s => a*s + b*s^3 + s^5*G s) from funext he]
  convert hu using 1
  norm_num
  ring

theorem O3.derivative_error (h : O3 F a b) (hf : AnalyticAt ℝ F 0) :
    ∃ K : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), |deriv F t - (a + 3*b*t^2)| ≤ K * |t|^4 := by
  obtain ⟨G,hG,_,hD⟩ := h.analytic hf
  have hc : ContinuousAt (fun t => 5*G t + t*deriv G t) 0 :=
    (continuousAt_const.mul hG.continuousAt).add (continuousAt_id.mul hG.deriv.continuousAt)
  obtain ⟨K,hK⟩ := Bound.of_limit hc.tendsto
  refine ⟨K,?_⟩
  filter_upwards [hK,hD] with t ht hd
  rw [hd.deriv,add_sub_cancel_left,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

end TriOctagon.M2Series
