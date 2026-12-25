module

public import TriOctagon.RadialMean

/-!
# Differentiated exterior averaging, GM02 (13)–(14)

Use the same compact density for the derivative and the original integral.
Uniform positive separation supplies one common bound for every source
point while differentiating in an arbitrary fixed direction.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.RadialPair

open Stores PosedSource MomentLaw MeasureTheory Set Topology Filter Real
open RadialSource RadialMean NewtonKernel

def Regular (f : V → ℝ) := ∀ u, 0 < magnitude u → ContinuousAt f u

def BoundedAway (f : V → ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ u, δ ≤ magnitude u → |f u| ≤ C

variable (P : Profile) {x : V}

theorem cloud_integrable {f : V → ℝ} (hf : Regular f) (hx : P.radius < magnitude x) :
    Integrable (fun u => P.value u * f (x+u)) :=
  product P (g := fun u => f (x+u)) (fun u hu =>
    (hf _ (local_pos P hx hu)).comp (f := fun y => x+y) (by fun_prop))

theorem next {f h : V → ℝ} (v : V)
    (hf : Regular f) (hh : Regular h) (hb : BoundedAway h)
    (hd : ∀ (y : ℝ → V) (t : ℝ), HasDerivAt y v t → 0 < magnitude (y t) →
      HasDerivAt (fun s => f (y s)) (h (y t)) t)
    (he : ∀ z, P.radius < magnitude z → RadialMean.mean P f z = f z)
    (hx : P.radius < magnitude x) : RadialMean.mean P h x = h x := by
  let δ := (magnitude x-P.radius)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨C,hC⟩ := hb δ hδ
  let p := fun t : ℝ => x+t • v
  let S := {t : ℝ | P.radius+δ < magnitude (p t)}
  have hp (t : ℝ) : HasDerivAt p v t := by
    simpa [p] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hs : S ∈ 𝓝 (0 : ℝ) := by
    change ∀ᶠ t in 𝓝 (0:ℝ), P.radius+δ < magnitude (p t)
    refine (radius_continuous.continuousAt.comp (hp 0).continuousAt).eventually (lt_mem_nhds ?_)
    simp only [Function.comp_apply,p,δ,zero_smul,add_zero]
    linarith
  have hl (t : ℝ) (ht : t ∈ S) : P.radius < magnitude (p t) :=
    lt_trans (lt_add_of_pos_right _ hδ) ht
  have h₀ : (0:ℝ) ∈ S := mem_of_mem_nhds hs
  have ht (t) (ht' : t ∈ S) (u : V) (hu : magnitude u ≤ P.radius) :
      δ ≤ magnitude (p t+u) := by
    have he' : P.radius+δ < magnitude (p t) := ht'
    exact (by linarith : δ ≤ magnitude (p t)-magnitude u).trans (within_ball _ _)
  let F := fun t u => P.value u*f (p t+u)
  let H := fun t u => P.value u*h (p t+u)
  have h₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := H) (bound := fun u => P.value u*C) hs
    (by filter_upwards [hs] with t ht' using
          (cloud_integrable P hf (hl t ht')).aestronglyMeasurable)
    (cloud_integrable P hf (hl _ h₀))
    (cloud_integrable P hh (hl _ h₀)).aestronglyMeasurable
    (by
      filter_upwards with u
      intro t ht'
      unfold H
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (P.nonneg u)]
      rcases le_or_gt (magnitude u) P.radius with hu|hu
      · exact mul_le_mul_of_nonneg_left (hC _ (ht t ht' u hu)) (P.nonneg u)
      · simp [outside P u hu])
    ((profile_integrable P).mul_const C) (by
      filter_upwards with u
      intro t ht'
      rcases le_or_gt (magnitude u) P.radius with hu|hu
      · exact (hd (fun s => p s + u) t ((hp t).add_const u)
          (hδ.trans_le (ht t ht' u hu))).const_mul (P.value u)
      · simp [F,H,outside P u hu,hasDerivAt_const])
  have h₂ : HasDerivAt (fun t => RadialMean.mean P f (p t)) (h (p 0)) 0 := by
    apply (hd p 0 (hp 0) (P.positive.trans (hl _ h₀))).congr_of_eventuallyEq
    filter_upwards [hs] with t ht' using he _ (hl _ ht')
  simpa only [H,RadialMean.mean,p,zero_smul,add_zero] using h₁.2.unique h₂

theorem grad_cont (v : V) : Regular (fun u => grad u v) := by
  intro u hu
  have hc := radius_continuous
  unfold grad invR
  exact ContinuousAt.mul (by unfold dot; fun_prop)
    (continuousAt_const.div (hc.continuousAt.pow _) (pow_ne_zero _ hu.ne'))

theorem hess_cont (v w : V) : Regular (fun u => hess u v w) := by
  intro u hu
  have hk (n : ℕ) : ContinuousAt (invR n) u :=
    continuousAt_const.div (radius_continuous.continuousAt.pow n) (pow_ne_zero n hu.ne')
  unfold hess
  exact ContinuousAt.sub (ContinuousAt.mul (by unfold dot; fun_prop) (hk _))
    (ContinuousAt.mul continuousAt_const (hk _))

theorem grad_bound (v : V) : BoundedAway (fun u => grad u v) := by
  intro δ hd
  refine ⟨magnitude v/δ^2,fun u hu => ?_⟩
  have hp := hd.trans_le hu
  change |grad u v| ≤ _
  rw [show grad u v = -dot (Forces.unit u) v/magnitude u^2 by
    rw [grad,invR,Forces.unit,Forces.dot_scale]; field_simp,
    abs_div,abs_neg,abs_of_pos (pow_pos hp 2)]
  exact div_le_div₀ (sqrt_nonneg _) (project (unit_sq hp) v)
    (by positivity) (pow_le_pow_left₀ hd.le hu _)

theorem hess_bound (v w : V) : BoundedAway (fun u => hess u v w) := by
  intro δ hd
  have hv : 0 ≤ magnitude v := sqrt_nonneg _
  have hw : 0 ≤ magnitude w := sqrt_nonneg _
  refine ⟨(3*magnitude v*magnitude w + |dot v w|)/δ^3,fun u hu => ?_⟩
  have hp := hd.trans_le hu
  have he : hess u v w =
      (3*dot (Forces.unit u) v * dot (Forces.unit u) w - dot v w)/magnitude u^3 := by
    rw [hess,invR,invR,Forces.unit,Forces.dot_scale,Forces.dot_scale]
    field_simp
  change |hess u v w| ≤ _
  rw [he,abs_div,abs_of_pos (pow_pos hp 3)]
  apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hd.le hu _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (project (unit_sq hp) v)
    (by norm_num)) (project (unit_sq hp) w) (abs_nonneg _) (by positivity)) le_rfl

theorem gradient (v : V) (hx : P.radius < magnitude x) :
    RadialMean.mean P (fun u => grad u v) x = grad x v :=
  next P v (fun _ => k_cont) (grad_cont v) (grad_bound v)
    (fun _ _ h₁ h₂ => newton_rate h₁ h₂) (fun _ => exterior P) hx

theorem hessian (v w : V) (hx : P.radius < magnitude x) :
    RadialMean.mean P (fun u => hess u v w) x = hess x v w :=
  next P v (grad_cont w) (hess_cont v w) (hess_bound v w)
    (fun _ _ h₁ h₂ => hessian_rate w h₁ h₂) (fun _ => gradient P w) hx

end TriOctagon.RadialPair
