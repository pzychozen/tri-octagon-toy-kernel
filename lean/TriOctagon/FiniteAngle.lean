module

public import TriOctagon.AngularProjection
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! Paper F, Theorem 4, equation (28). The leading displacement is
for the actual finite iterate of Native.step. No infinite-time exchange. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Real Filter Asymptotics Topology

def Smooth (f : ℝ → J) :=
  DifferentiableAt ℝ (fun t => (f t).C) 0 ∧
  DifferentiableAt ℝ (fun t => (f t).X) 0 ∧
  DifferentiableAt ℝ (fun t => (f t).E) 0 ∧
  DifferentiableAt ℝ (fun t => (f t).A) 0 ∧
  DifferentiableAt ℝ (fun t => (f t).D) 0 ∧
  DifferentiableAt ℝ (fun t => (f t).R) 0

set_option maxHeartbeats 1200000 in
theorem smooth_prod {j : ℝ → J} (hj : Smooth j) (a ε S : ℝ)
    {b y v : ℝ → ℝ} (hb : DifferentiableAt ℝ b 0) (hy : DifferentiableAt ℝ y 0)
    (hv : DifferentiableAt ℝ v 0) :
    Smooth (fun t => prod a ε t S (j t) (b t) (y t) (v t)) := by
  obtain ⟨hc,hx,he,ha,hd,hr⟩ := hj
  simp only [Smooth,prod]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> fun_prop

set_option maxHeartbeats 1200000 in
theorem smooth_next {j : ℝ → J} (hj : Smooth j) (a ε S : ℝ) :
    Smooth (fun t => nextJ a ε t S (j t)) := by
  refine smooth_prod hj a ε S (b := fun t => B t S (j t))
    (y := fun t => Y t S (j t)) (v := fun t => V t S (j t)) ?_ ?_ ?_
  all_goals
    obtain ⟨hc,hx,he,ha,hd,hr⟩ := hj
    first | unfold B | unfold Y | unfold V
    fun_prop

theorem smooth (a ε S : ℝ) (n : ℕ) : Smooth (fun t => lift a ε t S n) := by
  induction n with
  | zero =>
    simp only [Smooth,lift,Function.iterate_zero_apply,init]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> fun_prop
  | succ n ih =>
    simp only [lift,Function.iterate_succ_apply']
    exact smooth_next ih a ε S

theorem smooth_H (a ε S : ℝ) (n : ℕ) :
    DifferentiableAt ℝ (fun t => H t S (lift a ε t S n)) 0 := by
  obtain ⟨hc,hx,he,ha,hd,hr⟩ := smooth a ε S n
  unfold H K
  fun_prop

theorem smooth_K (a ε S : ℝ) (n : ℕ) :
    DifferentiableAt ℝ (fun t => K (lift a ε t S n)) 0 := by
  obtain ⟨hc,hx,he,ha,hd,hr⟩ := smooth a ε S n
  unfold K
  fun_prop

theorem atan_remainder : (fun t => arctan t - t) =O[𝓝 0] (fun t : ℝ => t^2) := by
  have ha : AnalyticAt ℝ arctan 0 :=
    (contDiff_omega_iff_analyticOnNhd.mp contDiff_arctan) 0 (Set.mem_univ _)
  obtain ⟨p,hp⟩ := ha
  have hu := hp.hasFDerivAt.unique (hasDerivAt_arctan 0).hasFDerivAt
  have he (t : ℝ) : p 1 (fun _ => t) = t := by
    have hv := DFunLike.congr_fun hu t
    change p 1 (fun _ => t) = t • ((1:ℝ)/(1+0^2)) at hv
    simpa using hv
  simpa only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,
    hp.coeff_zero,he,arctan_zero,zero_add,Real.norm_eq_abs,sq_abs]
    using hp.isBigO_sub_partialSum_pow 2

theorem angle_remainder {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0) :
    (fun h => arctan (h^4*f (h^2)) - h^4*f 0) =O[𝓝 0] (fun h : ℝ => h^6) := by
  have hs : Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 2
  have hv := hf.continuousAt.tendsto.comp hs
  have hu : Tendsto (fun h : ℝ => h^4 * f (h^2)) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 4).mul hv
  have hx : Tendsto (fun h : ℝ => h^2*f (h^2)^2) (𝓝 0) (𝓝 0) := by
    simpa using hs.mul (hv.pow 2)
  have hq : (fun h => (h^4*f (h^2))^2) =O[𝓝 0] (fun h : ℝ => h^6) :=
    ((isBigO_refl (fun h : ℝ => h^6) (𝓝 0)).mul (hx.isBigO_one ℝ)).congr
      (fun h => by ring) (fun h => by ring)
  have hr := (atan_remainder.comp_tendsto hu).trans hq
  have he := (isBigO_refl (fun h : ℝ => h^4) (𝓝 0)).mul (hf.isBigO_sub.comp_tendsto hs)
  exact (hr.add (he.congr_right (g₂ := fun h => h^6)
    (fun h => by simp only [Function.comp_apply]; ring))).congr_left
      (fun h => by simp only [Function.comp_apply]; ring)

def run (g ε φ : ℝ) (n : ℕ) (h : ℝ) := (Native.step ε g 0 1)^[n] (seed h φ)

/-- The positive denominator makes the arctangent the local signed atan2 branch. -/
theorem positive_projection {g : ℝ} (ha : 0 < 1-3*g) (ε φ : ℝ) (n : ℕ) :
    ∀ᶠ h in 𝓝 (0:ℝ), 0 < h → 0 < measure (run g ε φ n h) (perp φ) := by
  have hc := (smooth_H (1-3*g) ε (sin (3*φ)) n).continuousAt
  have hs : Tendsto (fun h : ℝ => h^2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).pow 2
  have hb := hc.tendsto.comp hs
  rw [base_denominator] at hb
  filter_upwards [hb.eventually (lt_mem_nhds (pow_pos ha n))] with h hh
  intro hp
  rw [run,orbit,denominator]
  exact mul_pos (by positivity) hh

/-- Equation (28) at arbitrary finite time. No restrictions on r = 1−3g−2ε. -/
theorem finite_angle {g : ℝ} (ha : 0 < 1-3*g) (ε φ : ℝ) (n : ℕ) :
    (fun h => angle (run g ε φ n h) φ - κ (1-3*g) ε n * h^4 * sin (6*φ))
      =O[𝓝 0] (fun h : ℝ => h^6) := by
  let a := 1-3*g
  let S := sin (3*φ)
  let f (t : ℝ) := K (lift a ε t S n) * sin (6*φ) / (2*H t S (lift a ε t S n))
  have hf : DifferentiableAt ℝ f 0 :=
    ((smooth_K a ε S n).mul_const _).div ((smooth_H a ε S n).const_mul 2)
      (by rw [base_denominator]; exact mul_ne_zero (by norm_num) (pow_pos ha n).ne')
  apply (angle_remainder hf).congr_left
  intro h
  rw [run,orbit,exact_angle]
  have hv : f 0 = κ a ε n * sin (6*φ) := by
    unfold f κ
    rw [base_denominator,lift_zero]
    ring
  rw [hv,show 1-3*g = a from rfl]
  unfold f S
  ring

end TriOctagon.Angular
