module

public import TriOctagon.D1Ray

/-! Uniform fifth-order remainder on the entire centered plane. Bound
the Hessian of the divided rate before multiplying by the alternating
product, so the estimate is valid even near coincident coefficients. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h : ℝ}

theorem hessian_bound (hf : Family δ ρ r y) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ h ∈ rangeH, ∀ x : Vec, ‖x‖ < d →
      AnalyticAt ℝ (dividedRate y) (h,x) ∧
      ‖fderiv ℝ (fderiv ℝ (dividedRate y)) (h,x)‖ ≤ K := by
  let H := fderiv ℝ (fderiv ℝ (dividedRate y))
  have hi : IsCompact rangeH := isCompact_Icc
  have ht : ContinuousOn (fun h => H (h,0)) rangeH := by
    intro h hh
    have hc : ContinuousAt H (h,0) := (rate_factor hf hh).1.fderiv.fderiv.continuousAt
    exact (hc.comp (f := fun t => (t,0)) (by fun_prop)).continuousWithinAt
  obtain ⟨C,hc⟩ := hi.exists_bound_of_continuousOn ht
  have he : ∀ᶠ x in 𝓝 (0:Vec), ∀ h ∈ rangeH, AnalyticAt ℝ (dividedRate y) (h,x) ∧
      ‖H (h,x)‖ ≤ |C|+1 := by
    apply hi.eventually_forall_of_forall_eventually
    intro h hh
    have ha := (rate_factor hf hh).1
    have hb : ‖H (h,0)‖ < |C|+1 :=
      lt_of_le_of_lt ((hc h hh).trans (le_abs_self C)) (by linarith)
    exact (continuous_swap.tendsto ((0:Vec),h)).eventually (ha.eventually_analyticAt.and
      ((ha.fderiv.fderiv.continuousAt.norm.eventually_lt continuousAt_const hb).mono
      (fun _ hx => hx.le)))
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨d,|C|+1,hd,by positivity,fun h hh x hx => hu (by simpa using hx) h hh⟩

theorem difference_bound (x : Vec) : |A x| ≤ 8*‖x‖^3 := by
  have hb (i j : Site) : |x i-x j| ≤ 2*‖x‖ := by
    rw [← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
  rw [A,abs_mul,abs_mul,show 8*‖x‖^3 = (2*‖x‖)*(2*‖x‖)*(2*‖x‖) by ring]
  gcongr <;> exact hb _ _

theorem uniform_drift (hf : Family δ ρ r y) :
    ∃ d K : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < K ∧ ∀ h ∈ rangeH, ∀ x : Vec, ‖x‖ < d → centered x →
      |dividedRate y (h,x) - cD h| ≤ K*‖x‖^2 ∧
      |rate y h x - cD h*A x| ≤ 8*K*‖x‖^5 := by
  obtain ⟨s,K,hs,hK,hu⟩ := hessian_bound hf
  obtain ⟨d,hd,hv⟩ := uniform_division hf
  refine ⟨min δ (min s d),K,lt_min hf.delta (lt_min hs hd),min_le_left _ _,hK,?_⟩
  intro h hh x hx hc
  obtain ⟨hs',hd'⟩ := lt_min_iff.mp (lt_min_iff.mp hx).2
  let S : Set Param := ({h}:Set ℝ) ×ˢ Metric.closedBall (0:Vec) ‖x‖
  have hS : Convex ℝ S := (convex_singleton h).prod (convex_closedBall _ _)
  have h0 : (h,(0:Vec)) ∈ S := ⟨rfl,by simp⟩
  have h1 : (h,x) ∈ S := ⟨rfl,by simp⟩
  have ht (p : Param) (hp : p ∈ S) : ‖p-(h,(0:Vec))‖ = ‖p.2‖ ∧ ‖p.2‖ ≤ ‖x‖ := by
    have he : p.1 = h := hp.1
    simp [Prod.norm_def,he,show ‖p.2‖ ≤ ‖x‖ by simpa using hp.2]
  have ha (p : Param) (hp : p ∈ S) : AnalyticAt ℝ (dividedRate y) p ∧
      ‖fderiv ℝ (fderiv ℝ (dividedRate y)) p‖ ≤ K := by
    have he : p.1 = h := hp.1
    exact hu p.1 (by rwa [he]) p.2 ((ht p hp).2.trans_lt hs')
  have hb (p : Param) (hp : p ∈ S) :
      ‖fderiv ℝ (dividedRate y) p - fderiv ℝ (dividedRate y) (h,0)‖ ≤ K*‖x‖ := by
    have hm := hS.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (ha z hz).1.fderiv.differentiableAt) (fun z hz => (ha z hz).2) h0 hp
    rw [(ht p hp).1] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (ht p hp).2 hK.le)
  have hm := hS.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (ha z hz).1.differentiableAt) hb h0 h1
  have he := (line_derivative (rate_factor hf hh).1 x).unique (centered_flat hf hh hc)
  rw [(ht _ h1).1,show (h,x) - ((h,(0:Vec)):Param) = (0,x) by simp,he,sub_zero,
    Real.norm_eq_abs,coefficient hf hh (actual_limit hf hh),mul_assoc,← sq] at hm
  refine ⟨hm,?_⟩
  rw [(hv x hd' h hh).2.1,show A x * dividedRate y (h,x) - cD h*A x =
    A x*(dividedRate y (h,x)-cD h) by ring, abs_mul]
  exact (mul_le_mul (difference_bound x) hm (abs_nonneg _) (by positivity)).trans_eq (by ring)

end TriOctagon.D1
