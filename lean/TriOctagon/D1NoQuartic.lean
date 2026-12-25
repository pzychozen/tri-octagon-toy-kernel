module

public import TriOctagon.D1Quotient

/-! The divided rate has zero linear contribution on the centered
coefficient plane. No oddness condition is imposed on arbitrary rays. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology Asymptotics

def line (h : ℝ) (x : Vec) (t : ℝ) : Param := (h,t • x)
theorem line_zero (h : ℝ) (x : Vec) : line h x 0 = (h,0) := by simp [line]
theorem line_tendsto (h : ℝ) (x : Vec) : Tendsto (line h x) (𝓝 0) (𝓝 (h,0)) := by
  rw [← line_zero h x]
  exact (show Continuous (line h x) by unfold line; fun_prop).tendsto 0

theorem line_derivative {g : Param → ℝ} {h : ℝ} (ha : AnalyticAt ℝ g (h,0)) (x : Vec) :
    HasDerivAt (fun t => g (line h x t)) (fderiv ℝ g (h,0) (0,x)) 0 := by
  have hd : HasDerivAt (line h x) (0,x) 0 := by
    refine (hasDerivAt_const 0 h).prodMk ?_
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (line_zero _ _).symm

theorem sum_swaps {x : Vec} (hc : centered x) :
    swap 0 x + swap 1 x + swap 2 x = 0 := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rw [centered,NormalForms.sum3] at hc
  rcases hi with rfl | rfl | rfl
  · exact hc
  · change x 2+x 0+x 1 = 0
    linarith
  · change x 1+x 2+x 0 = 0
    linarith

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h : ℝ}

theorem centered_flat (hf : Family δ ρ r y) (hh : h ∈ rangeH) {x : Vec} (hc : centered x) :
    HasDerivAt (fun t => dividedRate y (line h x t)) 0 0 := by
  let D := fderiv ℝ (dividedRate y) (h,0)
  have ha := (rate_factor hf hh).1
  have he (c : Site) : D (0,swap c x) = D (0,x) := by
    apply (line_derivative ha _).unique
    refine (line_derivative ha x).congr_of_eventuallyEq ?_
    filter_upwards [(line_tendsto h x).eventually (factor_symmetry hf hh c)] with t ht
    exact ht
  have hu : (((0:ℝ),swap 0 x) + (0,swap 1 x) + (0,swap 2 x) : Param) = 0 :=
    Prod.ext (by simp) (sum_swaps hc)
  have hz : D (0,x) = 0 := by
    have hs := congrArg D hu
    rw [map_add,map_add,he,he,he,map_zero] at hs
    linarith
  simpa only [show fderiv ℝ (dividedRate y) (h,0) (0,x) = 0 from hz] using line_derivative ha x

theorem centered_expansion (hf : Family δ ρ r y) (hh : h ∈ rangeH) {x : Vec}
    (hc : centered x) :
    (fun t => rate y h (t • x) - dividedRate y (h,0)*A x*t^3)
      =O[𝓝 0] (fun t : ℝ => t^5) := by
  have hm : AnalyticAt ℝ (fun t => dividedRate y (line h x t)) 0 := by
    have ha := (rate_factor hf hh).1
    rw [← line_zero h x] at ha
    exact ha.comp (show AnalyticAt ℝ (line h x) 0 by
      apply ContDiffAt.analyticAt; unfold line; fun_prop)
  obtain ⟨p,hp⟩ := hm
  have hu := hp.hasFDerivAt.unique (centered_flat hf hh hc).hasFDerivAt
  have hz (t : ℝ) : p 1 (fun _ => t) = 0 := by
    have hv := DFunLike.congr_fun hu t
    change p 1 (fun _ => t) = t • (0:ℝ) at hv
    simpa using hv
  have hs : (fun t => dividedRate y (line h x t) - dividedRate y (h,0))
      =O[𝓝 0] (fun t : ℝ => t^2) := by
    simpa only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
      hp.coeff_zero,hz,zero_add,add_zero,line_zero,Real.norm_eq_abs,sq_abs]
      using hp.isBigO_sub_partialSum_pow 2
  have hb := ((isBigO_refl (fun t : ℝ => t^3) (𝓝 0)).mul hs).const_mul_left (A x)
  refine hb.congr' ?_ (Eventually.of_forall fun t => by ring)
  filter_upwards [(line_tendsto h x).eventually (rate_factor hf hh).2] with t he
  change rate y h (t • x) = A (t • x) * dividedRate y (line h x t) at he
  rw [he]
  simp only [A,Pi.smul_apply,smul_eq_mul]
  ring

theorem ray_limit (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    Tendsto (fun t => rate y h (ray t) / (2*t^3)) (𝓝[≠] 0)
      (𝓝 (dividedRate y (h,0))) := by
  have ht : Tendsto (fun t => (h,ray t)) (𝓝[≠] 0) (𝓝 (h,0)) := by
    have hc : Continuous ray := by
      apply continuous_pi
      intro i
      unfold ray; split_ifs <;> fun_prop
    have hv : Tendsto ray (𝓝[≠] 0) (𝓝 0) := by
      simpa only [ray_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
    exact tendsto_const_nhds.prodMk_nhds hv
  obtain ⟨ha,he⟩ := rate_factor hf hh
  refine (ha.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually he,self_mem_nhdsWithin] with t hs hn
  have hv : t ≠ 0 := hn
  change rate y h (ray t) = A (ray t) * dividedRate y (h,ray t) at hs
  rw [hs,(ray_factor t).2,mul_div_cancel_left₀ _ (by positivity)]
  rfl

end TriOctagon.D1
