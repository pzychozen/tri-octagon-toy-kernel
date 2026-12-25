module

public import TriOctagon.ABCLeftMode
public import TriOctagon.ABCAttracting

/-! The multiplier belongs to the derivative of the original two-step
quotient at the exchanged pair, with the parameter held fixed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open BranchChart (q)
variable {u : U} {s : ℝ → V} {b : ℝ → ℝ}

theorem right_mode {D : V →L[ℝ] V} {l : V →L[ℝ] ℝ} {e : V} {r : ℝ}
    (hn : l e = 1) (he : ∀ v, l (D v) = r * l v) :
    ∃ v : V, v ≠ 0 ∧ D v = r • v := by
  let B := D - r • ContinuousLinearMap.id ℝ V
  by_contra! h
  have hi : Function.Injective B.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change D v - r • v = 0 at hv
    exact by_contra fun hn' => h v hn' (sub_eq_zero.mp hv)
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi e
  change D v - r • v = e at hv
  rw [← hv,map_sub,he,map_smul,smul_eq_mul,sub_self] at hn
  exact zero_ne_one hn

theorem twice_deriv {μ : ℝ} {y : V} {D : V →L[ℝ] V}
    (hc : q (model u μ) y = reflect y) (hd : HasFDerivAt (H u μ) D y) :
    HasFDerivAt (q (model u μ) ∘ q (model u μ)) (D.comp D) y := by
  have hf : H u μ y = y := by rw [H,hc,Strip.involution]
  have hh : HasFDerivAt (H u μ) D (H u μ y) := by rwa [hf]
  have he : H u μ ∘ H u μ = q (model u μ) ∘ q (model u μ) := by
    funext z
    simp only [Function.comp_apply,H,BranchChart.equivariant,Strip.involution]
  rw [← he]; exact hh.comp _ hd

def Multiplier (u : U) (μ : ℝ) (z : V) (ρ : ℝ) :=
  ∃ D : V →L[ℝ] V, HasFDerivAt (q (model u μ) ∘ q (model u μ)) D z ∧
    ∃ v : V, v ≠ 0 ∧ D v = ρ • v

theorem Germ.mode (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    {l : ℝ → V →L[ℝ] ℝ} {r : ℝ → ℝ}
    (he : ∀ᶠ a in 𝓝 (0:ℝ), l a (tangent u) = 1 ∧
      ∀ v, l a (moving u s a v) = r a * l a v) :
    ∀ᶠ a in 𝓝 (0:ℝ), Multiplier u (load s a) (stateAt u s a) (r a ^ 2) := by
  filter_upwards [hs.exchange hu fx,hs.joint_live hu fx,he] with a hc hd hn
  have ht : HasFDerivAt (H u (load s a)) (moving u s a) (stateAt u s a) :=
    tracked_derivative hd rfl rfl
  obtain ⟨v,hv,hv'⟩ := right_mode hn.1 hn.2
  refine ⟨_,twice_deriv hc ht,v,hv,?_⟩
  rw [ContinuousLinearMap.comp_apply,hv',map_smul,hv',smul_smul,sq]

theorem Germ.multiplier (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hb : PositiveLift s b) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0:ℝ), ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      Multiplier u μ (stateAt u s (b μ)) ρ ∧ |ρ - (1-4*slope u*μ)| ≤ K*μ^2 := by
  obtain ⟨l,r,_,hr,_,hd,he,hv,hl⟩ := hs.critical_pair hu fx
  obtain ⟨K,hK⟩ := hs.mult_error hu hb hd hr hv hl
  have hσ := (gains hu).1
  have hm : ∀ᶠ μ in 𝓝[>] (0:ℝ), K*μ < 4*slope u :=
    (continuousWithinAt_const.mul continuousWithinAt_id).eventually
      (gt_mem_nhds (by simpa using (show 0 < 4*slope u by positivity) :
        K*0 < 4*slope u))
  have ht := hb.tends.mono_right nhdsWithin_le_nhds
  have hn := hd.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by rw [hr]; norm_num))
  refine ⟨K,?_⟩
  filter_upwards [ht.eventually (hs.mode hu fx he),hb.right,ht.eventually hn,hK,hm,
    self_mem_nhdsWithin] with μ hc hμ hp ha hq hz
  rw [hμ] at hc
  refine ⟨_,pow_pos hp _,?_,hc,ha⟩
  nlinarith only [(abs_le.mp ha).2,mul_lt_mul_of_pos_right hq (show 0 < μ from hz)]

end TriOctagon.ABC
