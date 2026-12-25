module

public import TriOctagon.ABCAnalytic

/-! No graph is assumed here. At a positive root, positivity in the raw
patch forces a live quotient, so the residual varies smoothly in μ. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic BranchPatches Set Filter Topology
open Strip (V reflect)
open BranchChart (slice q)
variable {x : V} {i : ℕ} {μ : ℝ} {u : U}

theorem raw_bounds (hi : i < 128) (hx : x ∈ domain (record i)) :
    219 ≤ x 4 ∧ ‖x‖ ≤ 701 := by
  have hp := pass ⟨i,hi⟩
  have hd : ‖x-center (record i)‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
  have hc : 0 < (denom:ℝ) := by norm_num [denom]
  refine ⟨?_,?_⟩
  · have he := (norm_le_pi_norm _ (4:I)).trans hd
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at he
    have hz : 220 ≤ center (record i) 4 := by
      rw [center,le_div_iff₀ hc]
      exact_mod_cast hp.1
    linarith only [hz,he.1]
  · have he : ‖center (record i)‖ ≤ 700 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      intro j
      rw [Real.norm_eq_abs,center,abs_div,abs_of_pos hc,div_le_iff₀ hc]
      exact_mod_cast (hp.2 j).2.2.2
    linarith only [hd,he,norm_le_norm_sub_add (x) (center (record i))]

theorem raw_nu (hi : i < 128) (hx : x ∈ domain (record i)) :
    219/10000 ≤ ν x := by
  norm_num [ν,unscale,units,weight]
  linarith only [(raw_bounds hi hx).1]

theorem raw_positive (hu : Host u) (hi : i < 128) (hx : x ∈ domain (record i))
    (ht : μ ∈ interval i) (hm : 0 < μ) (j : Site) :
    0 < (slice u (chart u μ x) j).re := by
  have hv := raw_nu hi hx
  have hn : 0 < ν x := lt_of_lt_of_le (by norm_num) hv
  have hp : 0 < t μ x := div_pos hm hn
  have he : t μ x ≤ 1 := (div_le_one hn).mpr (by linarith only [hv,(within hi ht).2])
  have hj := host_gt hu j
  have h (k : I) : 0 < u j + t μ x * unscale x k := by
    have hz := (norm_le_pi_norm _ k).trans (raw_bounds hi hx).2
    rw [Real.norm_eq_abs,abs_le] at hz
    have hl : -1 < unscale x k := by
      fin_cases k <;> norm_num [unscale,units,weight] at hz ⊢ <;> linarith only [hz]
    nlinarith only [hj,hp,he,hl]
  simp only [slice]
  split_ifs
  · exact h 0
  · exact h 1
  · exact h 2

theorem root_smooth (hu : Host u) (hi : i < 128) (hx : x ∈ domain (record i))
    (ht : μ ∈ interval i) (hm : 0 < μ) (hz : residual u μ x = 0) :
    ContDiffAt ℝ ⊤ (fun b => residual u b x) μ := by
  have hn : 0 < ν x := lt_of_lt_of_le (by norm_num) (raw_nu hi hx)
  have hf := (equivalent hm hn).mp hz
  obtain ⟨hl,hg⟩ := live_of_outputs (positive_outputs hf (raw_positive hu hi hx ht hm))
  have hp : ContDiffAt ℝ ⊤ (fun b : ℝ => b) μ := contDiffAt_id
  have hv : ContDiffAt ℝ ⊤ (fun _ : ℝ => x) μ := contDiffAt_const
  have hc := chart_smooth u hp hv hm hn
  have hq : ContDiffAt ℝ ⊤ (fun b => q (model u b) (chart u b x)) μ :=
    (smooth_proj u).contDiffAt.comp μ (quotient_smooth hp
      ((smooth_slice u).contDiffAt.comp μ hc) hl hg)
  have hr := reflect.contDiff.contDiffAt.comp μ hc
  have hd := t_smooth hp hv hn
  have hh : 0 < t μ x := div_pos hm hn
  have ho : ContDiffAt ℝ ⊤ (fun b => ordinary u b x) μ := by
    refine contDiffAt_pi.mpr fun j => ?_
    have hn' := (contDiffAt_pi.mp hq j).sub (contDiffAt_pi.mp hr j)
    simp only [ordinary]
    by_cases hj : j.val < 3
    · simp only [hj,↓reduceIte]
      exact hn'.div hd hh.ne'
    · simp only [hj,↓reduceIte]
      exact hn'.div ((hd.sqrt hh.ne').pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr hh).ne')
  apply ho.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually_ne hm.ne'] with b hb
  simp [residual,show b ≠ 0 from hb]

end TriOctagon.ABC
