module

public import TriOctagon.AngularLimit
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Paper F, analytic passage in Theorem 8. The existence and uniformity
of the holomorphic extensions remain explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Filter Topology Asymptotics

theorem exchange {U : Set ℂ} (ho : IsOpen U) {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hu : TendstoLocallyUniformlyOn F f atTop U) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv j (F n)) (iteratedDeriv j f) atTop U ∧
    ∀ n, DifferentiableOn ℂ (iteratedDeriv j (F n)) U := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using And.intro hu hd
  | succ j ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.deriv (Eventually.of_forall ih.2) ho,fun n => (ih.2 n).deriv ho⟩

/-- Coefficients of h⁴ in a locally uniform holomorphic family of signed
angles at fixed phase strength. The fourth derivative carries 4! = 24. -/
theorem fourth {U : Set ℂ} (ho : IsOpen U) (h₀ : 0 ∈ U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) U)
    (hu : TendstoLocallyUniformlyOn F f atTop U) (φ : ℝ) {c : ℕ → ℂ} {l : ℂ}
    (hc : ∀ n, iteratedDeriv 4 (F n) 0 = 24*c n*Real.sin (6*φ))
    (hl : Tendsto c atTop (𝓝 l)) : iteratedDeriv 4 f 0 = 24*l*Real.sin (6*φ) := by
  apply tendsto_nhds_unique ((exchange ho hd hu 4).1.tendsto_at h₀)
  exact ((hl.const_mul 24).mul_const (Real.sin (6*φ) : ℂ)).congr'
    (Eventually.of_forall fun n => (hc n).symm)

theorem first_order {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    (fun t => f t - (f 0 + t * deriv f 0)) =O[𝓝 0] (fun t : ℂ => ‖t‖^2) := by
  have hd := h.differentiableAt.hasDerivAt
  obtain ⟨p,hp⟩ := h
  have hu := hp.hasFDerivAt.unique hd.hasFDerivAt
  have he (t : ℂ) : p 1 (fun _ => t) = t * deriv f 0 := DFunLike.congr_fun hu t
  simpa only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
    hp.coeff_zero,he,zero_add] using hp.isBigO_sub_partialSum_pow 2

/-- Equation (55) from the phase-jet variation (54) and locally uniform
holomorphic convergence in λ on a common neighborhood. -/
theorem perturbation {a ε : ℝ} (h : Range a ε)
    {v : ℕ → Z} {b : ℕ → ℝ} (hv : Variation a ε v b)
    {U : Set ℂ} (ho : IsOpen U) (h₀ : 0 ∈ U) {C : ℕ → ℂ → ℂ} {c : ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (C n) U)
    (hu : TendstoLocallyUniformlyOn C c atTop U)
    (hc : ∀ n, C n 0 = κ a ε n) (hb : ∀ n, deriv (C n) 0 = b n) :
    c 0 = constantTerm a ε ∧ deriv c 0 = slope a ε ∧
    (fun t => c t - (constantTerm a ε + t * slope a ε : ℂ))
      =O[𝓝 0] (fun t : ℂ => ‖t‖^2) := by
  have ha : c 0 = constantTerm a ε := by
    apply tendsto_nhds_unique (hu.tendsto_at h₀)
    exact ((Complex.continuous_ofReal.tendsto _).comp (coefficient_limit h)).congr'
      (Eventually.of_forall fun n => (hc n).symm)
  have hs : deriv c 0 = slope a ε := by
    apply tendsto_nhds_unique ((hu.deriv (Eventually.of_forall hd) ho).tendsto_at h₀)
    exact ((Complex.continuous_ofReal.tendsto _).comp (variation_limit h hv)).congr'
      (Eventually.of_forall fun n => (hb n).symm)
  refine ⟨ha,hs,?_⟩
  rw [← ha,← hs]
  exact first_order ((hu.differentiableOn (Eventually.of_forall hd) ho).analyticAt
    (ho.mem_nhds h₀))

end TriOctagon.Angular
