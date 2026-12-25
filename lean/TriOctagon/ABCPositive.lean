module

public import TriOctagon.ABCStart
public import TriOctagon.ABCLive

/-! Use a regular local inverse on the square-root parameter. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open scoped ContDiff
variable {u : U} {s : ℝ → V}

structure PositiveLift (s : ℝ → V) (b : ℝ → ℝ) : Prop where
  tends : Tendsto b (𝓝[>] 0) (𝓝[>] 0)
  right : ∀ᶠ μ in 𝓝[>] (0:ℝ), load s (b μ) = μ
  left : ∀ᶠ a in 𝓝[>] (0:ℝ), b (load s a) = a

theorem Germ.lift (hs : Germ u s) (hu : Host u) : ∃ b, PositiveLift s b := by
  have hn : 0 < ν (s 0) := hs.base.symm ▸ centre_nu hu
  have hr := hs.smooth_nu.sqrt hn.ne'
  have hd : ContDiffAt ℝ ∞ (dial s) 0 := contDiffAt_id.mul hr
  have ha : HasDerivAt (dial s) (Real.sqrt (ν (s 0))) 0 := by
    simpa only [one_mul,zero_mul,add_zero] using!
      (hasDerivAt_id' (0:ℝ)).mul (hr.differentiableAt (by simp)).hasDerivAt
  have he := hd.hasStrictDerivAt ha (by simp)
  have hp := (Real.sqrt_pos.mpr hn).ne'
  let f := he.localInverse _ _ _ hp
  have hz : dial s 0 = 0 := by simp [dial]
  have hf : f 0 = 0 := by
    have ht : f (dial s 0) = 0 := (he.eventually_left_inverse hp).self_of_nhds
    rwa [hz] at ht
  have hc : ContinuousAt f 0 := by
    have ht : ContinuousAt f (dial s 0) := (he.to_localInverse hp).hasDerivAt.continuousAt
    rwa [hz] at ht
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), dial s (f t) = t := by
    rw [← hz]; exact he.eventually_right_inverse hp
  have ht : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℝ))).sqrt.continuousWithinAt
      (s:=Set.Ioi 0) |>.tendsto
  have hL : Tendsto (fun μ => f (Real.sqrt μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def,hf] using hc.tendsto.comp ht
  refine ⟨fun μ => f (Real.sqrt μ),?_,?_,?_⟩
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hL,?_⟩
    filter_upwards [ht.eventually hh,self_mem_nhdsWithin] with μ hm hμ
    have hh' := Real.sqrt_pos.mpr (show 0 < μ from hμ)
    rw [← hm] at hh'
    exact pos_of_mul_pos_left hh' (Real.sqrt_nonneg _)
  · filter_upwards [ht.eventually hh,hL.eventually (hs.live_nu hu),self_mem_nhdsWithin]
      with μ hm hn' hp'
    have hw := congrArg (fun a : ℝ => a^2) hm
    simpa only [load,dial,mul_pow,Real.sq_sqrt hn'.le,
      Real.sq_sqrt (show 0 ≤ μ from (show 0 < μ from hp').le)] using hw
  · filter_upwards [(he.eventually_left_inverse hp).filter_mono nhdsWithin_le_nhds,
      (hs.live_nu hu).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha _ hp'
    rw [load,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq (show 0 ≤ a from (show 0 < a from hp').le)]
    exact ha

theorem Germ.positive_chart (hs : Germ u s) (hu : Host u) {b : ℝ → ℝ} (hb : PositiveLift s b) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), chart u μ (s (b μ)) = stateAt u s (b μ) ∧
      inverse u μ (stateAt u s (b μ)) = s (b μ) := by
  have ht := hb.tends.mono_right nhdsWithin_le_nhds
  filter_upwards [hb.right,ht.eventually (hs.live_nu hu),hb.tends.eventually self_mem_nhdsWithin,
    self_mem_nhdsWithin] with μ he hn ha hm
  have hp : 0 < b μ := ha
  have hh : t μ (s (b μ)) = b μ ^ 2 := by
    rw [t,div_eq_iff hn.ne']; exact he.symm
  have hh' : chart u μ (s (b μ)) = stateAt u s (b μ) := by
    simp only [stateAt,chart,arcAt,hh,Real.sqrt_sq hp.le]
  exact ⟨hh',hh' ▸ inverse_chart hu (show 0 < μ from hm) hn⟩

theorem Germ.amplitude (hs : Germ u s) (hu : Host u) {b : ℝ → ℝ} (hb : PositiveLift s b) :
    Tendsto (fun μ => b μ ^ 2 / μ) (𝓝[>] 0) (𝓝 (slope u / val u FlipJet.c)) := by
  have ht := hb.tends.mono_right nhdsWithin_le_nhds
  have hn : 0 < ν (s 0) := by rw [hs.base]; exact centre_nu hu
  have he := (hs.smooth_nu.continuousAt.tendsto.comp ht).inv₀ hn.ne'
  change Tendsto _ _ (𝓝 (ν (s 0))⁻¹) at he
  rw [hs.base,jet_scale,inv_div] at he
  apply he.congr'
  filter_upwards [hb.right,hb.tends.eventually self_mem_nhdsWithin,
    ht.eventually (hs.live_nu hu)] with μ hm ha hn'
  have hp : 0 < b μ := ha
  change (ν (s (b μ)))⁻¹ = _
  rw [eq_div_iff (by rw [← hm]; exact (mul_pos (pow_pos hp 2) hn').ne')]
  change b μ ^ 2 * ν (s (b μ)) = μ at hm
  linear_combination -(ν (s (b μ)))⁻¹ * hm + (b μ)^2 * inv_mul_cancel₀ hn'.ne'

end TriOctagon.ABC
