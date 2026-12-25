module

public import TriOctagon.PhaseCoefficient

/-! Joint-limit passage for a family of holomorphic angles. The input
contains no h coefficients, parameter derivatives or convergence of
either. Agreement with the real native dynamics is only needed locally. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real Filter Topology Asymptotics

variable {K U V : Set ℂ} [CompactSpace K]

theorem Window.read_deriv (w : Window K V) {P : ℂ → C(K, ℂ)} {p : C(K, ℂ)}
    (hp : HasDerivAt P p 0) {t : ℝ} (ht : (t:ℂ) ∈ V) :
    HasDerivAt (fun r : ℝ => read (P r) t) (read p t) 0 := by
  have he : HasDerivAt (fun r => P r ⟨(t:ℂ),w.sub ht⟩) (p ⟨(t:ℂ),w.sub ht⟩) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact (ContinuousMap.evalCLM ℂ ⟨(t:ℂ),w.sub ht⟩).hasFDerivAt.comp_hasDerivAt 0 hp
  simpa only [read_apply _ (w.sub ht)] using he.comp_ofReal

def Agrees (P : ℂ → C(K, ℂ)) (g ε φ : ℝ) (n : ℕ) :=
  ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ᶠ r : ℝ in 𝓝 0,
    read (P r) t = (angle (run g ε φ n t r) φ : ℂ)

theorem Window.identify (w : Window K V) {P : ℂ → C(K, ℂ)} {p : C(K, ℂ)}
    (hp : HasDerivAt P p 0) (hd : ∀ᶠ z in 𝓝 0, DifferentiableOn ℂ (read (P z)) V)
    {g ε φ : ℝ} {n : ℕ} (ha : 1-3*g ≠ 0) (hm : Agrees P g ε φ n) :
    fourth (P 0) = ((κ (1-3*g) ε n * sin (6*φ) : ℝ) : ℂ) ∧
    fourth p = ((shift (1-3*g) ε n * sin (6*φ) : ℝ) : ℂ) := by
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0, (t:ℂ) ∈ V := by
    have hs : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    exact hs.eventually (w.opened.eventually_mem w.zero)
  constructor
  · apply fourth_ratio w hd.self_of_nhds
    apply ((Complex.continuous_ofReal.tendsto _).comp (base_response g ε φ n ha)).congr'
    filter_upwards [hm] with t ht
    have hr := ht.self_of_nhds
    rw [Complex.ofReal_zero] at hr
    rw [hr]
    simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow]
    rfl
  · apply fourth_ratio w (w.differentiate hp hd).2
    apply ((Complex.continuous_ofReal.tendsto _).comp (finite_response g ε φ n ha)).congr'
    filter_upwards [he,hm,angle_path g ε φ n ha] with t ht hx hs
    have hw := (w.read_deriv hp ht).unique (hs.ofReal_comp.congr_of_eventuallyEq hx)
    simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow,hs.deriv,hw]

theorem limit_coefficient {g ε φ : ℝ} (hr : Range (1-3*g) ε)
    (w : Window K V) (ho : IsOpen U) (hu : 0 ∈ U)
    {F : ℕ → ℂ → C(K, ℂ)} {P : ℂ → C(K, ℂ)}
    (hp : ∀ n, DifferentiableOn ℂ (F n) U)
    (hd : ∀ n z, z ∈ U → DifferentiableOn ℂ (read (F n z)) V)
    (hm : ∀ n, Agrees (F n) g ε φ n)
    (hl : TendstoLocallyUniformlyOn F P atTop U) :
    fourth (P 0) = ((constantTerm (1-3*g) ε * sin (6*φ) : ℝ) : ℂ) ∧
    HasDerivAt (fun z => fourth (P z)) ((Angular.slope (1-3*g) ε * sin (6*φ) : ℝ) : ℂ) 0 ∧
    (fun z => fourth (P z) -
      (constantTerm (1-3*g) ε + z * Angular.slope (1-3*g) ε : ℂ) * sin (6*φ))
      =O[𝓝 0] (fun z : ℂ => ‖z‖^2) := by
  have ha := (hr.r0.trans hr.ra).ne'
  have hF (n : ℕ) := ((hp n).differentiableAt (ho.mem_nhds hu)).hasDerivAt
  have he (n : ℕ) : ∀ᶠ z in 𝓝 0, DifferentiableOn ℂ (read (F n z)) V :=
    (ho.eventually_mem hu).mono (hd n)
  have h₀ (n : ℕ) := w.identify (hF n) (he n) ha (hm n)
  have hx : DifferentiableOn ℂ P U :=
    hl.differentiableOn (Eventually.of_forall hp) ho
  have hy (z : ℂ) (hz : z ∈ U) : DifferentiableOn ℂ (read (P z)) V :=
    (w.uniform (hl.tendsto_at hz)).differentiableOn
      (Eventually.of_forall (fun n => hd n z hz)) w.opened
  have hz (z : ℂ) (h : z ∈ U) :=
    (w.differentiate (hx.differentiableAt (ho.mem_nhds h)).hasDerivAt
      ((ho.eventually_mem h).mono hy)).1
  have hc : fourth (P 0) = ((constantTerm (1-3*g) ε * sin (6*φ) : ℝ) : ℂ) := by
    apply tendsto_nhds_unique (w.extract (hl.tendsto_at hu)
      (Eventually.of_forall (fun n => hd n 0 hu)))
    apply ((Complex.continuous_ofReal.tendsto _).comp
      ((coefficient_limit hr).mul_const (sin (6*φ)))).congr'
    exact Eventually.of_forall fun n => (h₀ n).1.symm
  have hv : fourth (deriv P 0) = ((Angular.slope (1-3*g) ε * sin (6*φ) : ℝ) : ℂ) := by
    apply tendsto_nhds_unique (w.extract
      ((hl.deriv (Eventually.of_forall hp) ho).tendsto_at hu)
      (Eventually.of_forall (fun n => (w.differentiate (hF n) (he n)).2)))
    apply ((Complex.continuous_ofReal.tendsto _).comp
      ((converges hr).mul_const (sin (6*φ)))).congr'
    exact Eventually.of_forall fun n => (h₀ n).2.symm
  have hs := hz 0 hu
  rw [hv] at hs
  refine ⟨hc,hs,?_⟩
  have hw : DifferentiableOn ℂ (fun z => fourth (P z)) U :=
    fun z h => (hz z h).differentiableAt.differentiableWithinAt
  have ho' := first_order (hw.analyticAt (ho.mem_nhds hu))
  simpa only [hc,hs.deriv,Complex.ofReal_mul,add_mul,mul_assoc] using ho'

end TriOctagon.PhaseResponse
