module

public import TriOctagon.ABCCycle

/-! Uniqueness on the positive projection side for germs with the
specified normalized M2 limit. Neither a global patch bound nor
continuity of the competing germ is required. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Alternating
open BranchChart (slice q)
open Strip (V reflect)

variable {u : U} {s : ℝ → V} {b : ℝ → ℝ}

theorem unscaled_parameter {z : V} {μ : ℝ}
    (hm : 0 < μ) (hp : 0 < projection u z) :
    t μ (inverse u μ z) = projection u z^2 ∧
    projection u z^2 * ν (inverse u μ z) = μ := by
  rw [t,inverse_nu]
  constructor <;> field_simp

theorem unscaled_state (hu : Host u) {z : V} {μ : ℝ}
    (hm : 0 < μ) (hp : 0 < projection u z) :
    arcAt u (projection u z) (inverse u μ z) = z := by
  have h := chart_inverse hu hm hp
  simpa only [chart,(unscaled_parameter hm hp).1,Real.sqrt_sq hp.le,arcAt] using h

theorem projection_tends (hu : Host u) {z : ℝ → V}
    (hp : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < projection u (z μ))
    (hl : Tendsto (fun μ => inverse u μ (z μ)) (𝓝[>] 0) (𝓝 (m2 u))) :
    Tendsto (fun μ => projection u (z μ)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hn : Continuous ν := by unfold ν unscale; fun_prop
  have ht : Tendsto (fun μ => t μ (inverse u μ (z μ))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [t,zero_div,Function.comp_apply] using!
      (show Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div
        ((hn.tendsto _).comp hl) (centre_nu hu).ne'
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  apply hs.congr'
  filter_upwards [hp,self_mem_nhdsWithin] with μ hμ hm
  rw [(unscaled_parameter hm hμ).1,Real.sqrt_sq hμ.le]

theorem Germ.local_unique (hs : Germ u s) (hu : Host u) (hb : PositiveLift s b)
    {z : ℝ → V}
    (hz : ∀ᶠ μ in 𝓝[>] (0:ℝ), q (model u μ) (z μ) = reflect (z μ) ∧ 0 < projection u (z μ))
    (hl : Tendsto (fun μ => inverse u μ (z μ)) (𝓝[>] 0) (𝓝 (m2 u))) :
    z =ᶠ[𝓝[>] 0] fun μ => stateAt u s (b μ) := by
  have hp := projection_tends hu (hz.mono fun _ h => h.2) hl
  have huq := (hp.mono_right nhdsWithin_le_nhds).prodMk_nhds hl
  filter_upwards [hz,self_mem_nhdsWithin,huq.eventually hs.unique,hp.eventually hb.left]
    with μ hμ hm hi hb'
  have he := unscaled_state hu hm hμ.2
  have ht := (unscaled_parameter hm hμ.2).2
  have h : s (projection u (z μ)) = inverse u μ (z μ) := by
    apply hi
    rw [extended_iff u hμ.2.ne',he,ht]
    exact hμ.1
  have hw : load s (projection u (z μ)) = μ := by rw [load,h,ht]
  rw [hw] at hb'
  rw [hb',stateAt,h,he]

theorem Germ.native_unique (hs : Germ u s) (hu : Host u) (hb : PositiveLift s b)
    {z : ℝ → V}
    (hz : ∀ᶠ μ in 𝓝[>] (0:ℝ),
      Exchanged (model u μ) (slice u (z μ)) ∧ 0 < projection u (z μ))
    (hl : Tendsto (fun μ => inverse u μ (z μ)) (𝓝[>] 0) (𝓝 (m2 u))) :
    z =ᶠ[𝓝[>] 0] fun μ => stateAt u s (b μ) := by
  refine hs.local_unique hu hb ?_ hl
  filter_upwards [hz] with μ hμ
  refine ⟨?_,hμ.2⟩
  have hm : slice u (reflect (z μ)) = Readouts.mirror (slice u (z μ)) := by
    funext i
    apply Complex.ext <;> norm_num [slice,BranchChart.reflect_coord,Readouts.mirror]
    ring
  change BranchChart.proj u (quotient (model u μ) (slice u (z μ))) = reflect (z μ)
  rw [hμ.1.eqn,← hm,BranchChart.read_slice (FlipJet.pos hu 0)]

end TriOctagon.ABC
