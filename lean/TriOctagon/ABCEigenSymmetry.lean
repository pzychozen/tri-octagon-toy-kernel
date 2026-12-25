module

public import TriOctagon.ABCTangent
public import TriOctagon.ABCScale

/-! The reflected Jacobian along the exchange branch. Reversing the
signed amplitude conjugates this operator by the angular reflection. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open scoped ContDiff

variable {u : U} {s : ℝ → V}

def moving (u : U) (s : ℝ → V) (a : ℝ) := jac u (track u s a)

theorem Germ.moving_smooth (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ContDiffAt ℝ ∞ (moving u s) 0 := by
  have ht : ContDiffAt ℝ ∞ (track u s) 0 := hs.smooth_load.prodMk hs.smooth_state
  have hd : ContDiffAt ℝ ∞ (jac u) (track u s 0) := by
    rw [track,state_origin,show load s 0 = 0 by simp [load]]
    exact ((jointH_smooth hu fx).fderiv_right (m:=∞) (by simp)).clm_comp contDiffAt_const
  exact hd.comp _ ht

theorem Germ.moving_origin (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    moving u s 0 = L u :=
  tendsto_nhds_unique (hs.moving_smooth hu fx).continuousAt.tendsto (hs.jac_limit hu fx)

theorem central_origin (hu : Host u) (fx : FlipJet.Mu u u = u) :
    L u (tangent u) = tangent u := by
  obtain ⟨s,hs⟩ := start hu fx
  have ht : HasDerivAt (track u s) ((0:ℝ),tangent u) 0 := by
    have hh : HasDerivAt (load s) 0 0 := by
      simpa using! (((hasDerivAt_id' (0:ℝ)).pow 2).mul
        (hs.smooth_nu.differentiableAt (by simp)).hasDerivAt)
    exact hh.prodMk hs.direction
  have he : (jointH u ∘ track u s) =ᶠ[𝓝 0] stateAt u s := by
    filter_upwards [hs.exchange hu fx] with a ha
    change reflect (BranchChart.q (model u (load s a)) (stateAt u s a)) = _
    rw [ha,Strip.involution]
  have hd := (hs.joint_live hu fx).self_of_nhds.hasFDerivAt.comp_hasDerivAt 0 ht
  rw [← hs.moving_origin hu fx]
  exact hd.unique (hs.direction.congr_of_eventuallyEq he)

theorem Germ.moving_reflect (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ v : V, moving u s (-a) v = reflect (moving u s a (reflect v)) := by
  have hn : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [hs.even,hs.joint_live hu fx,hn.eventually (hs.joint_live hu fx)]
    with a he ha hb
  have hz : stateAt u s (-a) = reflect (stateAt u s a) := by rw [stateAt,he,arc_negative]; rfl
  have hm : load s (-a) = load s a := by rw [load,load,neg_sq,he]
  have h₁ : HasFDerivAt (H u (load s a)) (moving u s a) (reflect (stateAt u s (-a))) := by
    rw [hz,Strip.involution]
    exact jac_has (u:=u) (p:=track u s a) ha
  have h₂ : HasFDerivAt (H u (load s (-a))) (moving u s (-a)) (stateAt u s (-a)) :=
    jac_has (u:=u) (p:=track u s (-a)) hb
  rw [hm] at h₂
  have hd := reflect.hasFDerivAt.comp (stateAt u s (-a))
    (h₁.comp (stateAt u s (-a)) reflect.hasFDerivAt)
  have hc : reflect ∘ (H u (load s a) ∘ reflect) = H u (load s a) := by
    funext z
    simp only [Function.comp_apply,H,BranchChart.equivariant,Strip.involution]
  rw [hc] at hd
  exact fun v => DFunLike.congr_fun (h₂.unique hd) v

theorem tangent_reflect (u : U) : reflect (tangent u) = -tangent u := by
  funext i
  fin_cases i <;> norm_num [tangent,BranchChart.reflect_coord]

theorem read_reflect (u : U) (z : V) : readLine u (reflect z) = -readLine u z := by
  change projection u (reflect z) = -projection u z
  norm_num [projection,BranchChart.reflect_coord]
  ring

end TriOctagon.ABC
