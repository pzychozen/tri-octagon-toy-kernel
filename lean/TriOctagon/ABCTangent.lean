module

public import TriOctagon.ABCVelocity
public import TriOctagon.ABCStable
public import TriOctagon.ABCSuscept
public import TriOctagon.ABCGrowth

/-! Differentiate the moving fixed point equation. This separates the
derivative at fixed phase strength from the derivative along the family. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

variable {u : U} {s : ℝ → V}

def jointH (u : U) (p : ℝ × V) := H u p.1 p.2
def track (u : U) (s : ℝ → V) (a : ℝ) := (load s a, stateAt u s a)
def jac (u : U) (p : ℝ × V) :=
  (fderiv ℝ (jointH u) p).comp (ContinuousLinearMap.inr ℝ ℝ V)
def response (u : U) (s : ℝ → V) (a : ℝ) :=
  a⁻¹ • deriv (fun μ => H u μ (stateAt u s a)) (load s a)

theorem jointH_smooth (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ContDiffAt ℝ ⊤ (jointH u) (0,0) :=
  reflect.contDiff.contDiffAt.comp _ (M2Series.joint_analytic hu fx).contDiffAt

theorem jac_has {p : ℝ × V} (hd : DifferentiableAt ℝ (jointH u) p) :
    HasFDerivAt (H u p.1) (jac u p) p.2 := by
  have h : HasFDerivAt (fun z : V => (p.1,z)) (ContinuousLinearMap.inr ℝ ℝ V) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
  exact hd.hasFDerivAt.comp p.2 h

theorem Germ.track_zero (hs : Germ u s) : Tendsto (track u s) (𝓝 0) (𝓝 (0,0)) := by
  have hh := hs.smooth_load.continuousAt.tendsto.prodMk_nhds hs.smooth_state.continuousAt.tendsto
  rw [state_origin,show load s 0 = 0 by simp [load]] at hh
  exact hh

theorem Germ.jac_limit (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Tendsto (fun a => jac u (track u s a)) (𝓝 0) (𝓝 (L u)) := by
  have h := jointH_smooth hu fx
  have ht : ContinuousAt (jac u) (0,0) :=
    (h.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have he : L u = jac u (0,0) := (jac_has (h.differentiableAt (by simp))).fderiv
  rw [he]; exact ht.tendsto.comp hs.track_zero

theorem Germ.response_limit (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Tendsto (response u s) (𝓝[>] 0) (𝓝 (slope u • tangent u)) := by
  have ht := hs.smooth.continuousAt.tendsto
  rw [hs.base] at ht
  exact susceptibility hu fx (extended_smooth hu fx _) ht

theorem Germ.joint_live (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝 (0:ℝ), DifferentiableAt ℝ (jointH u) (track u s a) :=
  hs.track_zero.eventually (((jointH_smooth hu fx).eventually (by simp)).mono
    fun _ h => h.differentiableAt (by simp))

theorem Germ.tangent_identity (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), jac u (track u s a) (deriv (stateAt u s) a) =
      deriv (stateAt u s) a - stepScale s a • response u s a := by
  have he : (jointH u ∘ track u s) =ᶠ[𝓝 0] stateAt u s := by
    filter_upwards [hs.exchange hu fx] with a ha
    change reflect (BranchChart.q (model u (load s a)) (stateAt u s a)) = _
    rw [ha,Strip.involution]
  have hm := (hs.smooth_load.of_le (m:=1) (by simp)).eventually (by simp)
  have hz := (hs.smooth_state.of_le (m:=1) (by simp)).eventually (by simp)
  have hh := ((hs.joint_live hu fx).and (hm.and (hz.and he.eventuallyEq_nhds))).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [hh,self_mem_nhdsWithin] with a ha hp
  obtain ⟨h,h₁,h₂,h₃⟩ := ha
  have hd := (h₁.differentiableAt (by simp)).hasDerivAt
  have hv := (h₂.differentiableAt (by simp)).hasDerivAt
  have hq : HasDerivAt (track u s) (deriv (load s) a, deriv (stateAt u s) a) a :=
    hd.prodMk hv
  have hF := h.hasFDerivAt.comp_hasDerivAt a hq
  have hD := hF.deriv.symm.trans h₃.deriv_eq
  have hρ : HasDerivAt (fun μ : ℝ => (μ,stateAt u s a)) ((1:ℝ),(0:V)) (load s a) :=
    (hasDerivAt_id' (load s a)).prodMk (hasDerivAt_const (load s a) (stateAt u s a))
  have hr' := h.hasFDerivAt.comp_hasDerivAt (load s a) hρ
  have hr : HasDerivAt (fun μ => H u μ (stateAt u s a))
      (fderiv ℝ (jointH u) (track u s a) (1,0)) (load s a) :=
    hr'
  have hsplit : (deriv (load s) a,deriv (stateAt u s) a) =
      ((0:ℝ),deriv (stateAt u s) a) + deriv (load s) a • ((1:ℝ),(0:V)) := by
    ext <;> simp
  rw [hsplit,map_add,map_smul] at hD
  rw [stepScale,response,hr.deriv,smul_smul,mul_comm a, mul_assoc,
    mul_inv_cancel₀ (show 0 < a from hp).ne',mul_one]
  exact eq_sub_of_add_eq hD

end TriOctagon.ABC
