module

public import TriOctagon.SelectedAdvance

/-! RD §7. Scaling at fixed distinct coefficients and D1's ordinary rate jet. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Asymptotics Filter Topology
open scoped Real

theorem scales {x r : Vec} (ha : aligned x r) {s : ℝ → ℝ}
    (hs : AnalyticAt ℝ s 0) :
    ((fun h => raw h r - h^3*normalized 0 r) =O[𝓝 0] (fun h : ℝ => h^4)) ∧
    ((fun h => A x*s h - A x*s 0) =O[𝓝 0] (fun h : ℝ => h)) ∧
    ((fun h => h*(A x*s h) - h*(A x*s 0)) =O[𝓝 0] (fun h : ℝ => h^2)) := by
  have hf : DifferentiableAt ℝ (fun h => normalized h r) 0 := by
    unfold normalized scale Kh
    fun_prop
  have hC := (isBigO_refl (fun h : ℝ => h^3) (𝓝 0)).mul hf.isBigO_sub
  have hD := hs.differentiableAt.isBigO_sub.const_mul_left (A x)
  have hω := (isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul hD
  exact ⟨hC.congr (fun h => by rw [raw_normalized ha]; ring) (fun h => by ring),
    hD.congr (fun h => by ring) (fun h => by ring),
    hω.congr (fun h => by ring) (fun h => by ring)⟩

theorem nonzero_limits {x r : Vec} (ha : aligned x r) (hn : A x ≠ 0) {s : ℝ → ℝ}
    (hs : 0 < s 0) : normalized 0 r ≠ 0 ∧ A x*s 0 ≠ 0 ∧
      raw 0 r = 0 ∧ (0:ℝ)*(A x*s 0) = 0 := by
  have hv : V r ≠ 0 := by
    intro he
    apply hn
    rw [orientation ha,he,zero_mul,neg_zero]
  have ht : 0 < s₃ r := mul_pos (mul_pos (ha 0).1 (ha 1).1) (ha 2).1
  rw [generator ha,raw_normalized ha]
  exact ⟨div_ne_zero (neg_ne_zero.mpr hv) (by positivity),mul_ne_zero hn hs.ne',
    by simp,zero_mul _⟩

/-- D30 uses the reflected direction (-η,0,η). -/
def ray (η : ℝ) : Vec := fun i => if i = 0 then -η else if i = 1 then 0 else η

theorem ray_factor (η : ℝ) : centered (ray η) ∧ A (ray η) = 2*η^3 := by
  simp [centered,NormalForms.sum3,A,ray,show (2:Site) ≠ 0 by decide,
    show (2:Site) ≠ 1 by decide]
  ring

theorem flat_even {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) :
    (fun t => f t - f 0) =O[𝓝 0] (fun t : ℝ => t^2) := by
  obtain ⟨p,hp⟩ := ha
  have hd := hp.hasFDerivAt
  have hneg : HasFDerivAt f ((continuousMultilinearCurryFin1 ℝ ℝ ℝ) (p 1)) (-0) := by
    simpa only [neg_zero] using hd
  have hmirror := hneg.comp (f := fun x : ℝ => -x) 0 (hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).neg
  have hh : f =ᶠ[𝓝 0] f ∘ (fun t => -t) := he.mono fun _ e => e.symm
  have hu := hd.unique (hmirror.congr_of_eventuallyEq hh)
  have hz (t : ℝ) : p 1 (fun _ => t) = 0 := by
    have hh := DFunLike.congr_fun hu t
    rw [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,
      map_neg] at hh
    change p 1 (fun _ => t) = -p 1 (fun _ => t) at hh
    linarith
  simpa only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
    hp.coeff_zero,hz,zero_add,add_zero,Real.norm_eq_abs,sq_abs]
    using hp.isBigO_sub_partialSum_pow 2

theorem cubic_ray (h : ℝ) {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (-t) = f t) (hc : f 0 = cD h) :
    ((fun η => A (ray η)*f η - 2*cD h*η^3) =O[𝓝 0] (fun η : ℝ => η^5)) ∧
    ∀ᶠ η in 𝓝 (0:ℝ), A (ray (-η))*f (-η) = -(A (ray η)*f η) := by
  have hb := ((isBigO_refl (fun t : ℝ => t^3) (𝓝 0)).mul (flat_even ha he)).const_mul_left 2
  refine ⟨hb.congr (fun t => ?_) (fun t => by ring),?_⟩
  · rw [hc,(ray_factor t).2]
    ring
  · filter_upwards [he] with t ht
    rw [ht,(ray_factor _).2,(ray_factor _).2]
    ring

end TriOctagon.ResponseDrift
