module

public import TriOctagon.D1NoQuartic

/-! RD §6 and DRIFT §9. The sole remaining coefficient input is
separated from analytic existence, symmetry and the uniform comparison. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology Asymptotics

def onPlane (r : Vec → Vec) (x : P) := r x
def onPlaneRate (y : Param → Unknown) (z : P × ℝ) := dividedRate y (z.2,z.1)
def RayInput (y : Param → Unknown) (h : ℝ) :=
  Tendsto (fun t => rate y h (ray t) / (2*t^3)) (𝓝[≠] 0) (𝓝 (cD h))

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown}

theorem coefficient (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH) (hc : RayInput y h) :
    dividedRate y (h,0) = cD h := tendsto_nhds_unique (ray_limit hf hh) hc

theorem all_directions (hf : Family δ ρ r y) {h : ℝ} (hh : h ∈ rangeH) (hc : RayInput y h)
    {x : Vec} (hx : centered x) :
    (fun t => rate y h (t • x) - cD h*A x*t^3) =O[𝓝 0] (fun t : ℝ => t^5) := by
  rw [← coefficient hf hh hc]
  exact centered_expansion hf hh hx

theorem sign_comparison (hf : Family δ ρ r y)
    (hp : ∀ h ∈ rangeH, 0 < dividedRate y (h,0)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x : P, ‖x‖ < d → ∀ h ∈ rangeH,
      let c := normalized h (r x)
      let ν := rate y h x
      let t := ratio (onPlane r) (onPlaneRate y)
      AnalyticAt ℝ (response (onPlane r)) (x,h) ∧ AnalyticAt ℝ (onPlaneRate y) (x,h) ∧
      AnalyticAt ℝ t (x,h) ∧ 0 < response (onPlane r) (x,h) ∧ 0 < onPlaneRate y (x,h) ∧
      0 < t (x,h) ∧ (c = 0 ↔ x.val 0 = x.val 1 ∨ x.val 1 = x.val 2 ∨ x.val 2 = x.val 0) ∧
      (ν = 0 ↔ c = 0) ∧ (0 < c ↔ 0 < ν) ∧ (c < 0 ↔ ν < 0) ∧ ν = t (x,h)*c := by
  have hr : AnalyticAt ℝ (onPlane r) 0 := by
    have ha := (hf.aligned 0 (by simpa using hf.delta)).2.1
    exact ha.comp (f := fun x : P => x.val) (plane.subtypeL.analyticAt _)
  have hr₀ : onPlane r 0 = 1 := hf.base
  have hu : ∀ᶠ x in 𝓝 (0:P), ∀ h ∈ rangeH,
      AnalyticAt ℝ (response (onPlane r)) (x,h) ∧ AnalyticAt ℝ (onPlaneRate y) (x,h) ∧
      0 < response (onPlane r) (x,h) ∧ 0 < onPlaneRate y (x,h) ∧
      rate y h x = A x * onPlaneRate y (x,h) := by
    apply (show IsCompact rangeH from isCompact_Icc).eventually_forall_of_forall_eventually
    intro h hh
    have ha := response_analytic hr hr₀ h
    obtain ⟨hb,he⟩ := rate_factor hf hh
    let u (p : P × ℝ) : Param := (p.2,p.1)
    have hv : AnalyticAt ℝ u (0,h) := by
      apply ContDiffAt.analyticAt
      exact ContDiffAt.prodMk (by fun_prop) (plane.subtypeL.contDiff.contDiffAt.comp (0,h) (f := Prod.fst) contDiffAt_fst)
    have hb' : AnalyticAt ℝ (onPlaneRate y) (0,h) := hb.comp (f := u) hv
    have hpos : 0 < response (onPlane r) (0,h) := by
      change 0 < SC h (onPlane r 0)
      rw [hr₀,leading_response]
      exact lt_of_lt_of_le (by norm_num) (lower_response hh)
    have hp' : 0 < onPlaneRate y (0,h) := hp h hh
    exact ha.eventually_analyticAt.and (hb'.eventually_analyticAt.and
      ((continuousAt_const.eventually_lt ha.continuousAt hpos).and
        ((continuousAt_const.eventually_lt hb'.continuousAt hp').and
          (hv.continuousAt.tendsto.eventually he))))
  obtain ⟨e,he,hU⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min e δ,lt_min he hf.delta,min_le_right _ _,?_⟩
  intro x hx h hh
  obtain ⟨ha,hb,hc,hd,ht⟩ := hU (show x ∈ Metric.ball (0:P) e by
    simpa using (lt_min_iff.mp hx).1) h hh
  refine ⟨ha,hb,hb.div ha hc.ne',hc,hd,div_pos hd hc,?_⟩
  rw [ht]
  exact correspondence (hf.aligned x (lt_min_iff.mp hx).2).1 hc hd

theorem positive_quotient (hf : Family δ ρ r y) (hc : ∀ h ∈ rangeH, RayInput y h) :
    ∀ h ∈ rangeH, 0 < dividedRate y (h,0) := by
  intro h hh
  rw [coefficient hf hh (hc h hh)]
  exact lt_of_lt_of_le (by positivity) (lower_drift hh)

end TriOctagon.D1
