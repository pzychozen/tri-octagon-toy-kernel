module

public import TriOctagon.OriginsRemoval
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! SRG Origins (21d)–(21i). The finite part changes sign between the
derivative and its negative. The mode family matters even with a fixed
subtraction, as the half-integer example shows. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real

open Asymptotics

def slopeTail (t : ℝ) := 5*remainder t + t*deriv remainder t

theorem tail_regular (t : ℝ) : AnalyticAt ℝ slopeTail t := by
  have hr := analytic_remainder t
  have hd := hr.deriv
  unfold slopeTail
  fun_prop

theorem slope_regular (t : ℝ) :
    HasDerivAt R (1/12 - t^2/240 + t^4*slopeTail t) t := by
  have h := (analytic_remainder t).differentiableAt.hasDerivAt
  have a := (hasDerivAt_id' t).div_const 12
  have b := ((hasDerivAt_id' t).pow 3).div_const 720
  have c := ((hasDerivAt_id' t).pow 5).mul h
  convert (a.sub b).add c using 1
  · rfl
  unfold slopeTail
  norm_num
  ring

theorem removed_slope : deriv R 0 = 1/12 := by
  simpa using (slope_regular 0).deriv

theorem even_regular_slope (t : ℝ) : deriv R (-t) = deriv R t := by
  have hd := ((analytic_R (-t)).differentiableAt.hasDerivAt.comp t (hasDerivAt_id' t).neg)
  have hr : HasDerivAt (fun s => R (-s)) (-deriv R t) t := by
    simp_rw [regular_odd]
    exact (analytic_R t).differentiableAt.hasDerivAt.neg
  simpa using hd.unique hr

theorem derivative_finite {t : ℝ} (ht : t ≠ 0) : deriv R t = deriv G t + 1/t^2 := by
  have h := ((generator_derivative ht).sub ((hasDerivAt_id' t).inv ht)).add_const (1/2)
  have hR : HasDerivAt R (-S t - (-1)/t^2) t := by
    apply h.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ht] with y hy
    simpa [one_div] using regular_part hy
  rw [hR.deriv,(generator_derivative ht).deriv]
  ring

theorem weighted_finite {t : ℝ} (ht : t ≠ 0) : S t - 1/t^2 = -deriv R t := by
  rw [derivative_finite ht,(generator_derivative ht).deriv]
  ring

theorem laurent {t : ℝ} (ht : t ≠ 0) :
    G t = 1/t-1/2+t/12-t^3/720+t^5*remainder t ∧
    deriv G t = -1/t^2 + 1/12 - t^2/240 + t^4*slopeTail t ∧
    S t = 1/t^2 - 1/12 + t^2/240 - t^4*slopeTail t := by
  have hr := regular_part ht
  unfold R at hr
  have hd := derivative_finite ht
  have hw := weighted_finite ht
  rw [(slope_regular t).deriv] at hd hw
  rw [neg_div]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem errors :
    (fun t => G t - (1/t-1/2+t/12-t^3/720)) =O[𝓝[≠] (0:ℝ)] (fun t => t^5) ∧
    (fun t => S t - (1/t^2 - 1/12 + t^2/240)) =O[𝓝[≠] (0:ℝ)] (fun t => t^4) := by
  have aux (f : ℝ → ℝ) (hf : ContinuousAt f 0) (k : ℕ) :
      (fun t => t^k * f t) =O[𝓝[≠] (0:ℝ)] (fun t => t^k) := by
    simpa using ((isBigO_refl (fun t : ℝ => t^k) (𝓝[≠] 0)).mul
      ((hf.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).isBigO_one (F:=ℝ)))
  constructor
  · apply (aux remainder (analytic_remainder 0).continuousAt 5).congr' _ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(laurent ht).1]; ring
  · apply (aux (fun t => -slopeTail t) (tail_regular 0).continuousAt.neg 4).congr' _
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [(laurent ht).2.2]; ring

theorem finite_limits :
    Tendsto (fun t => deriv G t + 1/t^2) (𝓝[>] 0) (𝓝 (1/12)) ∧
    Tendsto (fun t => S t - 1/t^2) (𝓝[>] 0) (𝓝 (-1/12)) := by
  have h := ((analytic_R 0).deriv.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  rw [removed_slope] at h
  constructor
  · exact h.congr' (Eventually.mono self_mem_nhdsWithin
      fun t ht => derivative_finite (ne_of_gt ht))
  · rw [neg_div]
    exact h.neg.congr' (Eventually.mono self_mem_nhdsWithin
      fun t ht => (weighted_finite (ne_of_gt ht)).symm)

def shifted (t : ℝ) := 1/(2*Real.sinh (t/2))

theorem half_difference {t : ℝ} (h : t ≠ 0) : shifted t = G (t/2) - G t := by
  have hp : exp (t/2) ≠ 0 := (exp_pos _).ne'
  have ha : exp (t/2) - 1 ≠ 0 := regular (by exact div_ne_zero h (by norm_num))
  have hb : exp (t/2) + 1 ≠ 0 := by positivity
  have hx : exp t - 1 = (exp (t/2)-1)*(exp (t/2)+1) := by
    nth_rw 1 [show t = t/2 + t/2 by ring]
    rw [exp_add]
    ring
  have hy : 2*sinh (t/2) = (exp (t/2)-1)*(exp (t/2)+1)/exp (t/2) := by
    rw [sinh_eq,exp_neg]
    field_simp
    ring
  rw [shifted,G,G,hx,hy]
  field_simp
  ring

theorem half_slope {t : ℝ} (h : t ≠ 0) :
    -deriv shifted t - 1/t^2 = (S (t/2) - 1/(t/2)^2)/2 - (S t - 1/t^2) := by
  have ha := (generator_derivative (div_ne_zero h (by norm_num : (2:ℝ) ≠ 0))).comp t
    ((hasDerivAt_id' t).div_const 2)
  have hb : HasDerivAt shifted (-S (t/2)*(1/2) - -S t) t := by
    apply (ha.sub (generator_derivative h)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds h] with y hy
    exact half_difference hy
  rw [hb.deriv]
  field_simp
  ring

theorem shifted_limit :
    Tendsto (fun t => -deriv shifted t - 1/t^2) (𝓝[>] 0) (𝓝 (1/24)) := by
  have ht : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds
      (a:=(0:ℝ)) (s:=Set.Ioi 0))).div_const (2:ℝ), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_pos hy (by norm_num)
  rw [show (1:ℝ)/24 = (-1/12)/2 - -1/12 by norm_num]
  exact (((finite_limits.2.comp ht).div_const 2).sub finite_limits.2).congr'
    (Eventually.mono self_mem_nhdsWithin fun t ht => (half_slope (ne_of_gt ht)).symm)

end TriOctagon.OriginsProbe
