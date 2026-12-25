module

public import TriOctagon.PhaseFinite
public import TriOctagon.PhaseSlice

/-! Identifying a holomorphic coefficient by real seed amplitudes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology Real

theorem ratio_analytic {f : ℂ → ℂ} {n : ℕ} {b : ℂ} (h : AnalyticAt ℂ f 0)
    (he : Tendsto (fun t : ℝ => f t / (t:ℂ)^n) (𝓝[≠] 0) (𝓝 b)) :
    (Function.swap dslope 0)^[n] f 0 = b := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  induction n generalizing f with
  | zero =>
    simp only [pow_zero,div_one] at he
    exact tendsto_nhds_unique (h.continuousAt.tendsto.comp ht) he
  | succ n ih =>
    have h₀ : f 0 = 0 := by
      have hv := he.mul (ht.pow (n+1))
      rw [zero_pow (by omega : n+1 ≠ 0),mul_zero] at hv
      refine tendsto_nhds_unique (h.continuousAt.tendsto.comp ht) (hv.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t hne
      change t ≠ 0 at hne
      exact div_mul_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hne))
    rw [Function.iterate_succ_apply]
    apply ih (h.dslope 0)
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t hne
    change t ≠ 0 at hne
    have hn := Complex.ofReal_ne_zero.mpr hne
    simp only [dslope_of_ne _ hn,slope_def_field,sub_zero,h₀]
    field_simp
    ring

theorem fourth_ratio {K V : Set ℂ} (w : Window K V) {f : C(K, ℂ)}
    (h : DifferentiableOn ℂ (read f) V) {b : ℂ}
    (he : Tendsto (fun t : ℝ => read f t / (t:ℂ)^4) (𝓝[≠] 0) (𝓝 b)) :
    fourth f = b := by
  have ha := h.analyticAt (w.opened.mem_nhds w.zero)
  rw [← ratio_analytic ha he,← (ha.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope 4).coeff_zero 1,
    ← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,
    FormalMultilinearSeries.coeff_ofScalars]
  norm_num [fourth,Nat.factorial]

theorem base_response (g ε φ : ℝ) (n : ℕ) (ha : 1-3*g ≠ 0) :
    Tendsto (fun t => angle (base g ε φ n t) φ / t^4)
      (𝓝[≠] 0) (𝓝 (κ (1-3*g) ε n * sin (6*φ))) := by
  let j := jet (1-3*g) ε n
  obtain ⟨c,h⟩ := shape g ε φ n
  obtain ⟨hn,_,⟨_,_,hd⟩,_⟩ := h.project
  have hj : j.A ≠ 0 := by unfold j; rw [(leading _ _ _).2]; exact pow_ne_zero n ha
  have hD : j.A*√3 ≠ 0 := by positivity
  let r (t : ℝ) := -measure (base g ε φ n t) (q φ)/measure (base g ε φ n t) (perp φ)
  have hr : Tendsto (fun t => r t / t^4) (𝓝[≠] 0) (𝓝 (κ (1-3*g) ε n * sin (6*φ))) := by
    have he : -((j.R-j.X*j.D)*weight φ)/(j.A*√3) = κ (1-3*g) ε n * sin (6*φ) := by
      rw [κ,K,(leading _ _ _).1,← (leading _ _ _).2,weight]
      change _ = (1*j.R - j.X*j.D) / (2*j.A) * sin (6*φ)
      field_simp
    rw [← he]
    apply ((fifth_term hn).neg.div (first_term hd) hD).congr'
    filter_upwards [self_mem_nhdsWithin,(first_term hd).eventually_ne hD] with t ht hd'
    change t ≠ 0 at ht
    have hp : measure (base g ε φ n t) (perp φ) ≠ 0 := by intro hz; apply hd'; rw [hz,zero_div]
    simp only [r,Pi.div_apply]
    field_simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have he := hr.mul (ht.pow 4)
    rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t hne
    change t ≠ 0 at hne
    exact div_mul_cancel₀ _ (pow_ne_zero _ hne)
  have hw : Tendsto (dslope arctan 0) (𝓝 0) (𝓝 1) := by
    have he := (continuousAt_dslope_same.mpr (differentiableAt_arctan 0)).tendsto
    simpa [dslope_same,(hasDerivAt_arctan _).deriv] using he
  have hs := hr.mul (hw.comp hv)
  rw [mul_one] at hs
  apply hs.congr'
  exact Eventually.of_forall fun t => by
    change r t / t^4 * dslope arctan 0 (r t) = arctan (r t)/t^4
    rw [div_mul_eq_mul_div]
    simp [show r t * dslope arctan 0 (r t) = arctan (r t) by
      simpa using sub_smul_dslope arctan 0 (r t)]

end TriOctagon.PhaseResponse
