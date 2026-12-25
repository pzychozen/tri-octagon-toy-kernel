module

public import TriOctagon.PhaseScaleUniform
public import TriOctagon.PhaseScaleFactor

/-! The scalar fourth coefficient for nonzero phase strength and full uniform sine factor in Paper F (61). -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric
variable {r z : ℝ} {L : ℂ → C(Disc r,ℂ)}

theorem Family.harmonic (h : Family g ε φ r L) (hz : |z| < r) (c : ℕ → ℝ)
    (hc : ∀ n, Tendsto (fun t => angle (run g ε φ n t z) φ / t^4)
      (𝓝[≠] 0) (𝓝 (c n * Real.sin (6*φ)))) :
    Tendsto (fun n => (c n:ℂ) * Real.sin (6*φ)) atTop (𝓝 (fourth (L z))) := by
  obtain ⟨T,H,hL⟩ := h.witness
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self h.positive,ball_subset_closedBall⟩
  have hu : (z:ℂ) ∈ ball 0 r := by simpa [mem_ball] using hz
  have hm : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:={0}ᶜ))
  apply (w.extract (hL.tendsto_at hu) (Eventually.of_forall fun n =>
    H.seed w n _ hu)).congr'
  refine Eventually.of_forall fun n => fourth_ratio w (H.seed w n _ hu) ?_
  have hv := (Complex.continuous_ofReal.tendsto _).comp (hc n)
  rw [Complex.ofReal_mul] at hv
  apply hv.congr'
  filter_upwards [hm.eventually (closedBall_mem_nhds _ h.positive),self_mem_nhdsWithin] with t he hn
  simp only [Function.comp_apply,Complex.ofReal_div,Complex.ofReal_pow,H.read_real n he hu hn]

def anchor := Real.pi/12

theorem anchor_sine : Real.sin (6*anchor) = 1 := by
  rw [show 6*anchor = Real.pi/2 by unfold anchor; ring,Real.sin_pi_div_two]

theorem Family.factor {P : ℂ → C(Disc r,ℂ)} (h : Family g ε φ r L)
    (p : Family g ε anchor r P) (hz : |z| < r) :
    fourth (L z) = fourth (P z) * Real.sin (6*φ) := by
  have hu : (z:ℂ) ∈ ball 0 r := by simpa [mem_ball] using hz
  have hb : (1-3*g)*(1-9*z) ≠ 0 := by
    obtain ⟨T,H,_⟩ := h.witness
    have ha := (T.valid _ (T.stays (H _ hu 0 (mem_closedBall_self h.positive.le)) 0)).2.2.1
    change (1-3*(g:ℂ))*(1-9*(z:ℂ)) ≠ 0 at ha
    exact_mod_cast ha
  choose c hc using finite_factor hb ε
  have ht := p.harmonic hz c (fun n => hc n anchor)
  simp only [anchor_sine,Complex.ofReal_one,mul_one] at ht
  exact tendsto_nhds_unique (h.harmonic hz c (fun n => hc n φ)) (ht.mul_const _)

/-- Paper F, Theorem 8, equation (61). The scalar coefficient is fixed before
    the seed angle is chosen. Both constants are uniform in that angle. -/
theorem phase_law (hr : Range (1-3*g) ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ K : ℂ → ℂ,
      AnalyticOnNhd ℂ K (ball 0 r) ∧
      K 0 = (constantTerm (1-3*g) ε:ℂ) ∧
      HasDerivAt K (Angular.slope (1-3*g) ε:ℂ) 0 ∧
      (∀ z ∈ ball (0:ℂ) r, ‖K z - (constantTerm (1-3*g) ε +
        z * Angular.slope (1-3*g) ε)‖ ≤ ‖z‖^2*(2/r)^6) ∧
      ∀ φ : ℝ, ∃ F : ℂ × ℂ → ℂ, Limiting g ε φ r (ball 0 r) F ∧
        ∀ t z : ℝ, |t| < r → |z| < r →
          ‖F (t,z) - (t:ℂ)^4 * Real.sin (6*φ) * K z‖ ≤ |t|^6*(2/r)^6 := by
  obtain ⟨r,hp,h⟩ := native_limit hr
  obtain ⟨P,p⟩ := h anchor
  obtain ⟨h0,h1,_⟩ := p.coefficients
  simp only [anchor_sine,mul_one] at h0 h1
  refine ⟨r,hp,fun z => fourth (P z),?_,h0,h1,?_,?_⟩
  · have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
      ⟨isOpen_ball,mem_ball_self hp,ball_subset_closedBall⟩
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    exact fun x hx => (w.differentiate (p.parameter.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
      ((isOpen_ball.eventually_mem hx).mono p.seed)).1.differentiableAt.differentiableWithinAt
  · intro z hz
    simpa only [anchor_sine,Complex.ofReal_one,mul_one] using p.quadratic hz
  · intro ψ
    obtain ⟨L,hL⟩ := h ψ
    refine ⟨_,hL.analytic,?_⟩
    intro t z ht hz
    have he := hL.sixth ht hz
    rw [hL.factor p hz,mul_comm (fourth (P z)),← mul_assoc] at he
    exact he


/-- Positive physical seeds stay in the right half-plane of the oriented
    measurement. The arctangent used throughout is the principal atan2 value. -/
theorem Tube.oriented (T : Tube g ε φ) {t z : ℝ}
    (hw : ((t:ℂ),(z:ℂ)) ∈ T.domain) (ht : 0 < t)
    (hb : 0 < (1-3*g)*(1-9*z)) (n : ℕ) :
    let u := run g ε φ n t z
    0 < measure u (perp φ) ∧
      angle u φ = Complex.arg ⟨measure u (perp φ), -measure u (q φ)⟩ := by
  let u := run g ε φ n t z
  have hp : 0 < measure u (perp φ) := by
    have h : measure u (perp φ) = dot (chirality u) (perp φ) := by
      simp [dot,chirality,components,Angular.measure,triple,Readouts.area,
        show (1:Site) ≠ 0 by decide,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
    rw [h,T.factored_path hw ht.ne' n]
    have e : ∀ (x : ℝ) (v : Vec), dot (x • v) (perp φ) = x * dot v (perp φ) := by
      intro x v; simp [dot,mul_add,mul_assoc]
    rw [e,dot_project]
    exact mul_pos (mul_pos (pow_pos hb n) ht) (zero_lt_one.trans (T.valid _ (T.stays hw n)).2.2.2.2.1)
  let y : ℂ := ⟨measure u (perp φ), -measure u (q φ)⟩
  have hs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (show 0 < y.re from hp)))
  refine ⟨hp,?_⟩
  change Real.arctan (y.im/y.re) = y.arg
  rw [← Complex.tan_arg,Real.arctan_tan hs.1 hs.2]

end TriOctagon.PhaseScale
