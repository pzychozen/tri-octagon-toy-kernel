module

public import TriOctagon.ABCEigen
public import TriOctagon.ABCEigenSlope
public import TriOctagon.ABCEigenSymmetry
public import TriOctagon.ABCEvenRate

/-! Select the continued simple mode of the reflected differential.
Reflection of the dual vector supplies the normalized eigenpair at -a. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology FlipArithmetic
open Strip (V reflect)
open scoped ContDiff

variable {u : U} {s : ℝ → V}

theorem Germ.critical_pair (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∃ (l : ℝ → V →L[ℝ] ℝ) (r : ℝ → ℝ), l 0 = readLine u ∧ r 0 = 1 ∧
      ContDiffAt ℝ ∞ l 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
      (∀ᶠ a in 𝓝 (0:ℝ), l a (tangent u) = 1 ∧
        ∀ v, l a (moving u s a v) = r a * l a v) ∧
      (∀ᶠ a in 𝓝 (0:ℝ), r (-a) = r a) ∧
      Tendsto (fun a => (r a - 1)/a^2) (𝓝[>] 0) (𝓝 (-2*val u FlipJet.c)) := by
  have hm := hs.moving_origin hu fx
  have hh : moving u s 0 (tangent u) = tangent u := hm ▸ central_origin hu fx
  have hv : ∀ v, readLine u v = 0 → readLine u (moving u s 0 v) = 0 ∧
      ‖moving u s 0 v‖ ≤ 9/10 * ‖v‖ := by
    rw [hm]
    exact stable_origin hu fx ((extended_smooth hu fx _).of_le (by simp))
  obtain ⟨l,r,hl,hr,gl,gr,he,hq⟩ :=
    left_pair (hs.moving_smooth hu fx) (read_tangent hu) hh hv
  have hL := gl.continuousAt.tendsto
  rw [hl] at hL
  refine ⟨l,r,hl,hr,gl,gr,he,?_,hs.left_slope hu fx hL (he.mono fun _ h => h.2)⟩
  let m := fun a => -(l a).comp reflect
  have hc : ContinuousAt m 0 := (gl.continuousAt.clm_comp continuousAt_const).neg
  have hz : m 0 = readLine u := by
    ext v
    change -(l 0 (reflect v)) = _
    rw [hl,read_reflect,neg_neg]
  have ht : Tendsto (fun a : ℝ => (-a,m a,r a)) (𝓝 0) (𝓝 (0,readLine u,1)) := by
    have hp := (continuous_neg.tendsto (0:ℝ)).prodMk_nhds
      (hc.tendsto.prodMk_nhds gr.continuousAt.tendsto)
    rw [hz,hr,neg_zero] at hp
    exact hp
  filter_upwards [ht.eventually hq,he,hs.moving_reflect hu fx] with a h ha hf
  have h₁ : m a (tangent u) = 1 := by
    change -(l a (reflect (tangent u))) = _
    rw [tangent_reflect,map_neg,neg_neg,ha.1]
  have h₂ (v : V) : m a (moving u s (-a) v) = r a * m a v := by
    change -(l a (reflect (moving u s (-a) v))) = r a * -(l a (reflect v))
    rw [hf,Strip.involution,ha.2,mul_neg]
  exact (h h₁ h₂).2

end TriOctagon.ABC
