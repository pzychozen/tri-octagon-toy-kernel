module

public import TriOctagon.ABCPositive
public import TriOctagon.ABCClose

/-! Transfer the smooth germ to an actual exchanged native pair and
identify it with the selected graph wherever the patch bounds apply. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Alternating
open BranchChart (slice q)
open Strip (V reflect)
variable {u : U} {s : ℝ → V} {b : ℝ → ℝ}

theorem Germ.normalized (hs : Germ u s) (hu : Host u) (hb : PositiveLift s b) :
    Tendsto (fun μ => inverse u μ (stateAt u s (b μ))) (𝓝[>] 0) (𝓝 (m2 u)) := by
  have ht := hs.smooth.continuousAt.tendsto.comp (hb.tends.mono_right nhdsWithin_le_nhds)
  rw [hs.base] at ht
  exact ht.congr' ((hs.positive_chart hu hb).mono fun _ h => h.2.symm)

theorem Germ.oriented (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hb : PositiveLift s b) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), q (model u μ) (stateAt u s (b μ)) = reflect (stateAt u s (b μ)) ∧
      0 < projection u (stateAt u s (b μ)) := by
  filter_upwards [hb.right,(hb.tends.mono_right nhdsWithin_le_nhds).eventually (hs.exchange hu fx),
    hb.tends.eventually self_mem_nhdsWithin] with μ hm he hp
  rw [hm] at he
  exact ⟨he,by rw [stateAt,projection_arc hu]; exact hp⟩

theorem Germ.link (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hb : PositiveLift s b) (h : Raw u) {f : ℝ → V} (hf : Graph (residual u) f) :
    branch u f =ᶠ[𝓝[>] 0] fun μ => stateAt u s (b μ) :=
  identify_normalized hu (supply_continuity hu fx h) hf (hs.oriented hu fx hb)
    (hs.normalized hu hb)

theorem Germ.real_parts (hs : Germ u s) (hu : Host u) :
    ∀ᶠ a in 𝓝 (0:ℝ), ∀ i, 0 < (slice u (stateAt u s a) i).re := by
  have ht := (smooth_slice u).continuous.continuousAt.comp hs.smooth_state.continuousAt
  rw [eventually_all]
  intro i
  have hc := Complex.continuous_re.continuousAt.comp ((continuous_apply i).continuousAt.comp ht)
  apply hc.eventually (lt_mem_nhds _)
  simpa [Function.comp_apply,state_origin,slice] using FlipJet.pos hu i

theorem Germ.exchanged (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Exchanged (model u (load s a)) (slice u (stateAt u s a)) := by
  filter_upwards [(hs.real_parts hu).filter_mono nhdsWithin_le_nhds,
    (hs.exchange hu fx).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a hx he ha
  have hpos (i : Site) : 0 < (model u (load s a)).u i := FlipJet.pos hu i
  have hp : Positive (model u (load s a)) (slice u (stateAt u s a)) := by
    refine ⟨(Alternating.anchor (model u (load s a)) (slice u (stateAt u s a))).re,?_,
      Complex.ext rfl (StripCase.plane _ (hpos 0) _)⟩
    rw [Alternating.anchor,Complex.re_sum]
    exact Finset.sum_pos (fun i _ => by simpa using mul_pos (hpos i) (hx i)) Finset.univ_nonempty
  obtain ⟨hl,hg⟩ := live_of_outputs (positive_outputs he hx)
  refine BranchChart.exchange (hpos 0) hp hl hg he ?_
  by_contra! hz
  have hpr : 0 < projection u (stateAt u s a) := by rw [stateAt,projection_arc hu]; exact ha
  simp [projection,hz.1,hz.2] at hpr

theorem local_exchange (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∃ z : ℝ → V, (∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < projection u (z μ) ∧
      Exchanged (model u μ) (slice u (z μ))) ∧
      Tendsto (fun μ => inverse u μ (z μ)) (𝓝[>] 0) (𝓝 (m2 u)) ∧
      Tendsto (fun μ => projection u (z μ)^2/μ) (𝓝[>] 0) (𝓝 (slope u / val u FlipJet.c)) ∧
      (Raw u → ∀ f, Graph (residual u) f → branch u f =ᶠ[𝓝[>] 0] z) := by
  obtain ⟨s,hs⟩ := start hu fx
  obtain ⟨b,hb⟩ := hs.lift hu
  refine ⟨fun μ => stateAt u s (b μ),?_,hs.normalized hu hb,?_,fun h _ hf => hs.link hu fx hb h hf⟩
  · filter_upwards [hs.oriented hu fx hb,hb.right,hb.tends.eventually (hs.exchanged hu fx)]
      with μ he hm hc
    rw [hm] at hc
    exact ⟨he.2,hc⟩
  · simpa only [stateAt,projection_arc hu] using hs.amplitude hu hb

end TriOctagon.ABC
