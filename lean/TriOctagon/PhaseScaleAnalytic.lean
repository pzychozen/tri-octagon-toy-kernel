module

public import TriOctagon.PhaseScaleWindow

/-! Cauchy evaluation on the seed circle. The supremum-norm parameter limit defines a genuine two-variable holomorphic map. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric
variable {r : ℝ}

theorem read_continuous {K : Set ℂ} (f : C(K,ℂ)) : ContinuousOn (read f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext x
  exact read_apply _ x.2

abbrev Circ (r : ℝ) := ↥(sphere (0:ℂ) r)
abbrev Disc (r : ℝ) := ↥(closedBall (0:ℂ) r)

def edge (r : ℝ) : C(Circ r,Disc r) :=
  ⟨fun z => ⟨z,sphere_subset_closedBall z.2⟩,continuous_subtypeVal.subtype_mk _⟩

def contour (hr : 0 < r) : C(Circ r,ℂ) →L[ℂ] ℂ := by
  let op : C(Circ r,ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => circleIntegral (read f) 0 r
    map_add' := by
      intro f g
      rw [← circleIntegral.integral_add
        ((read_continuous f).circleIntegrable hr.le) ((read_continuous g).circleIntegrable hr.le)]
      exact circleIntegral.integral_congr hr.le fun z hz => by simp [read_apply _ hz]
    map_smul' := by
      intro a f
      rw [RingHom.id_apply,← circleIntegral.integral_smul]
      exact circleIntegral.integral_congr hr.le fun z hz => by simp [read_apply _ hz] }
  exact op.mkContinuous (2*Real.pi*r) fun f =>
    circleIntegral.norm_integral_le_of_norm_le_const hr.le fun z hz => by
      rw [read_apply _ hz]; exact f.norm_coe_le_norm _

def resolvent (p : ℂ × ℂ) := (p.1-p.2)⁻¹

theorem resolvent_smooth (x : ℂ) (hx : x ∈ ball (0:ℂ) r) :
    ∀ y ∈ sphere (0:ℂ) r, ContDiffAt ℂ 1 resolvent (y,x) := by
  intro y hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr fun e => (mem_ball.mp hx).ne (e ▸ mem_sphere.mp hy)
  exact (contDiffAt_fst.sub contDiffAt_snd).inv h

theorem formula (hr : 0 < r) (f : C(Disc r,ℂ))
    (hd : DifferentiableOn ℂ (read f) (ball 0 r)) {x : ℂ} (hx : x ∈ ball (0:ℂ) r) :
    (2 * Real.pi * Complex.I)⁻¹ * contour hr
      (sectionMap (sphere 0 r) resolvent x * ContinuousMap.compCLM ℂ ℂ (edge r) f) = read f x := by
  have hf : DiffContOnCl ℂ (read f) (ball 0 r) :=
    ⟨hd,(read_continuous f).mono closure_ball_subset_closedBall⟩
  refine Eq.trans ?_ (hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hx)
  apply congrArg (fun z : ℂ => (2 * Real.pi * Complex.I)⁻¹ * z)
  apply circleIntegral.integral_congr hr.le
  intro y hy
  simp only [read_apply _ hy,mul_apply,restriction (resolvent_smooth _ hx),
    read_apply _ (sphere_subset_closedBall hy)]
  rfl

theorem joint_analytic (hr : 0 < r) {U : Set ℂ} (ho : IsOpen U) {L : ℂ → C(Disc r,ℂ)}
    (hd : DifferentiableOn ℂ L U) (hs : ∀ z ∈ U, DifferentiableOn ℂ (read (L z)) (ball 0 r)) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ => read (L w.2) w.1) (ball 0 r ×ˢ U) := by
  intro w hw
  have h₁ := (holomorphic_section isOpen_ball (resolvent_smooth (r:=r))).analyticAt
    (isOpen_ball.mem_nhds hw.1)
  have h₂ := (ContinuousMap.compCLM ℂ ℂ (edge r)).analyticAt (L w.2)
  have ha := (h₁.comp (f:=Prod.fst) analyticAt_fst).mul
    ((h₂.comp (hd.analyticAt (ho.mem_nhds hw.2))).comp (f:=Prod.snd) analyticAt_snd)
  have hb := ((contour hr).analyticAt _).comp ha
  apply (analyticAt_const.mul hb).congr (g:=fun v => read (L v.2) v.1)
  filter_upwards [(isOpen_ball.prod ho).eventually_mem hw] with v hv
  exact formula hr _ (hs _ hv.2) hv.1

end TriOctagon.PhaseScale
