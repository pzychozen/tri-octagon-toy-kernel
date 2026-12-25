module

public import TriOctagon.ABCColumn

/-! # Parameter susceptibility on the signed flip chart

The correction may follow any path converging to the limiting solution.
No control on its derivative or its rate of convergence is needed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Set
open Strip (V reflect)
open scoped ContDiff

variable {u : U}

namespace Response

/-- A continuously differentiable even coordinate vanishing at zero
is little-o of the signed radius uniformly along a converging path. -/
theorem even_small {f : ℝ × V → ℝ} {v : V} {s : ℝ → V}
    (hd : ContDiffAt ℝ 1 f (0,v)) (he : ∀ a x, f (-a,x) = f (a,x))
    (hz : ∀ x, f (0,x) = 0) (hs : Tendsto s (𝓝 0) (𝓝 v)) :
    Tendsto (fun a => a⁻¹ * f (a,s a)) (𝓝[>] 0) (𝓝 0) := by
  let d (p : ℝ × V) := fderiv ℝ f p (1,0)
  have hc : ContinuousAt d (0,v) := (hd.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hp : ∀ᶠ p in 𝓝 ((0:ℝ),v), HasDerivAt (fun t => f (t,p.2)) (d p) p.1 := by
    filter_upwards [hd.eventually (by simp)] with p h
    obtain ⟨a,x⟩ := p
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun y => (y,x)) (l:=f) a
      ((hasDerivAt_id' a).prodMk (hasDerivAt_const a x))
  have hd0 : d (0,v) = 0 := by
    have hder : HasDerivAt (fun t => f (t,v)) (d (0,v)) 0 := hp.self_of_nhds
    have hrev : (fun t => f (-t,v)) = fun t => f (t,v) := funext (fun t => he t v)
    have hq := congrArg (fun g : ℝ → ℝ => deriv g 0) hrev
    change deriv (fun t => (fun a => f (a,v)) (-t)) 0 = deriv (fun a => f (a,v)) 0 at hq
    rw [deriv_comp_neg (fun a => f (a,v)) (0:ℝ),neg_zero,hder.deriv] at hq
    linarith
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear : ∀ᶠ p in 𝓝 ((0:ℝ),v), dist (d p) 0 < ε := by
    have h := hc.tendsto.eventually (Metric.ball_mem_nhds _ hε)
    rw [hd0] at h
    exact h
  obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp (hp.and hnear)
  have hsmall : Tendsto (fun t => (t,s t)) (𝓝[>] 0) (𝓝 ((0:ℝ),v)) :=
    (tendsto_id.prodMk_nhds hs).mono_left nhdsWithin_le_nhds
  filter_upwards [hsmall.eventually (Metric.ball_mem_nhds _ hδ),self_mem_nhdsWithin] with a ha ha'
  have ha0 : 0 < a := ha'
  have hmax : a < δ ∧ dist (s a) v < δ := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos ha0,max_lt_iff] using ha
  have hsub (t : ℝ) (ht : t ∈ Set.Icc 0 a) := hB (y:=(t,s a)) (by
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact max_lt (ht.2.trans_lt hmax.1) hmax.2)
  obtain ⟨w,hw,hval⟩ := exists_hasDerivAt_eq_slope (fun t => f (t,s a)) (fun t => d (t,s a)) ha0
      (fun t ht => (hsub t ht).1.continuousAt.continuousWithinAt)
      (fun t ht => (hsub t (Set.Ioo_subset_Icc_self ht)).1)
  rw [hz,sub_zero,sub_zero,div_eq_inv_mul] at hval
  rw [← hval]
  exact (hsub w (Set.Ioo_subset_Icc_self hw)).2

theorem radial_limit {i : I} (hi : i.val < 3) {s : ℝ → V}
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    (hs : Tendsto s (𝓝 0) (𝓝 (m2 u))) :
    Tendsto (fun a => a⁻¹ * column u (a,s a) i) (𝓝[>] 0) (𝓝 0) := by
  apply even_small (contDiffAt_pi.mp (column_smooth hd) i) _ _ hs
  · exact fun a x => congrFun (column_even u a x) i
  · intro x
    rw [column_zero]
    fin_cases i <;> first | solve | norm_num [tangent] | norm_num at hi

def gain (a : ℝ) (i : I) := if i.val < 3 then (1:ℝ) else -a

theorem output_coord (u : U) {a : ℝ} (ha : a ≠ 0) (x : V) (μ : ℝ) (i : I) :
    reflect (BranchChart.q (model u μ) (arcAt u a x)) i =
      arcAt u a x i + a^2 * gain a i * extended u a (x + ((μ-a^2*ν x)/a^2) • direction) i := by
  simp only [extended,ite_eq_right ha,numeratorAt,ν_shift,arc_shift]
  rw [show a^2*(ν x + (μ-a^2*ν x)/a^2) = μ by field_simp; ring]
  simp only [gain,BranchChart.reflect_coord,power]
  split <;> field_simp <;> ring

theorem varying {a : ℝ} (ha : a ≠ 0) {x : V}
    (hd : DifferentiableAt ℝ (fun p : ℝ × V => extended u p.1 p.2) (a,x)) :
    deriv (fun μ => reflect (BranchChart.q (model u μ) (arcAt u a x))) (a^2*ν x) =
      fun i => gain a i * column u (a,x) i := by
  let z (μ : ℝ) := (μ - a^2*ν x)/a^2
  have hz : z (a^2*ν x) = 0 := by simp [z]
  have hz' : HasDerivAt z (1/a^2) (a^2*ν x) :=
    ((hasDerivAt_id' _).sub_const (a^2*ν x)).div_const _
  have hc : HasDerivAt (fun t : ℝ => extended u a (x+t • direction)) (column u (a,x)) 0 :=
    (column_deriv (u:=u) hd).differentiableAt.hasDerivAt
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  have hi := hasDerivAt_pi.mp hc i
  rw [← hz] at hi
  have hh := (((hi.comp _ hz').const_mul (a^2 * gain a i)).const_add (arcAt u a x i))
  simp only [output_coord u ha x]
  convert! hh using 1
  field_simp

end Response

open TriOctagon.ABC.Response

/-- First-order partial response of the reflected map to its independent
parameter, with the input state held fixed when taking the derivative.
The conclusion uses only the divided chart's smoothness at the base point
and the limiting correction. -/
theorem susceptibility (_hu : Host u) (_fx : FlipJet.Mu u u = u)
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    {s : ℝ → V} (hs : Tendsto s (𝓝 0) (𝓝 (m2 u))) :
    Tendsto (fun a => a⁻¹ • deriv (fun μ =>
      reflect (BranchChart.q (model u μ) (arcAt u a (s a)))) (a^2*ν (s a)))
      (𝓝[>] 0) (𝓝 ((9 * val u FlipJet.m₁) • tangent u)) := by
  have hc : Tendsto (fun a => (a,s a)) (𝓝[>] 0) (𝓝 ((0:ℝ),m2 u)) :=
    (tendsto_id.prodMk_nhds hs).mono_left nhdsWithin_le_nhds
  have hk := hc.eventually ((hd.of_le (m:=1) (by simp)).eventually (by simp))
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ),
      deriv (fun μ => reflect (BranchChart.q (model u μ) (arcAt u a (s a)))) (a^2*ν (s a)) =
        fun i => gain a i * column u (a,s a) i := by
    filter_upwards [hk,self_mem_nhdsWithin] with a hda ha
    exact varying (show 0 < a from ha).ne' (hda.differentiableAt (by simp))
  apply tendsto_pi_nhds.mpr
  intro i
  by_cases hi : i.val < 3
  · have hz : ((9 * val u FlipJet.m₁) • tangent u) i = (0:ℝ) := by
      fin_cases i <;> first | solve | norm_num [tangent] | norm_num at hi
    rw [hz]
    apply (radial_limit hi hd hs).congr'
    filter_upwards [he] with a ha
    rw [ha,Pi.smul_apply,smul_eq_mul,gain,ite_eq_left hi,one_mul]
  · have hb := ((contDiffAt_pi.mp (column_smooth hd) i).continuousAt.tendsto.comp hc).neg
    rw [column_zero,Pi.smul_apply,smul_eq_mul,neg_mul,neg_neg] at hb
    apply hb.congr'
    filter_upwards [he,self_mem_nhdsWithin] with a ha ha'
    have ha0 : 0 < a := ha'
    rw [ha,Pi.smul_apply,smul_eq_mul,gain,ite_eq_right hi]
    simp only [Function.comp_apply]
    field_simp

end TriOctagon.ABC
