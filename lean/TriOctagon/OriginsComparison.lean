module

public import TriOctagon.OriginsCotangent
public import TriOctagon.OriginsCycle
public import TriOctagon.OriginsFinitePart
public import TriOctagon.OriginsReflection
public import TriOctagon.RingEstimate
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The actual finite sums and the actual exponential cutoff have the
same subtracted limit. Their bulk terms and parameter domains differ. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real

namespace Cycle
open Asymptotics

theorem from_spectrum {n : ℕ} (h : 1 < n) :
    1/(4*π) * ∑ k ∈ Finset.range n, √(RingEstimate.eigenvalue 1 n k) = sum n := by
  have hn : (1:ℝ) < n := by exact_mod_cast h
  have hp := pi_pos
  have hh : (n:ℝ)/(2*π) = 1/(4*π)*(2*n) := by ring
  rw [sum,hh,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : (k:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
  have hs := sin_nonneg_of_nonneg_of_le_pi
    (by positivity : 0 ≤ π/n*k) (by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hk'.le hp.le)
  rw [RingEstimate.eigenvalue,div_one,← div_mul_eq_mul_div,← mul_pow,Real.sqrt_sq (by positivity)]

def approximation (n : ℕ) :=
  -1/12 - π^2/(720*(n:ℝ)^2) - π^4/(30240*(n:ℝ)^4)

def coefficientN (n : ℕ) := (π/2)^6 * residue (angle n) / 4

theorem exact_remainder {n : ℕ} (h : 1 < n) :
    sum n - bulk n = approximation n + (1/(n:ℝ))^6 * coefficientN n := by
  have hn : (1:ℝ) < n := by exact_mod_cast h
  have hp := pi_pos
  have hs : sum n = (n:ℝ)^2/π^2 * (angle n * (cos (angle n)/sin (angle n))) := by
    rw [sum_eq h,← mul_assoc,show (n:ℝ)^2/π^2 * angle n = n/(2*π) by
      unfold angle; field_simp]
  rw [hs,bulk_eq h,expansion (above_zero h).ne',P,approximation,coefficientN,angle]
  field_simp
  ring

theorem scale_limit : Tendsto angle atTop (𝓝 0) := by
  have hx : angle = (fun n : ℕ => (π/2)/n) := by funext n; unfold angle; ring
  rw [hx]
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem coefficient_limit : Tendsto coefficientN atTop (𝓝 ((π/2)^6 * residue 0 / 4)) :=
  (tendsto_const_nhds.mul (residue_analytic.continuousAt.tendsto.comp scale_limit)).div_const 4

theorem estimate :
    (fun n => sum n - bulk n - approximation n) =O[atTop] (fun n : ℕ => (1/(n:ℝ))^6) := by
  have h := (isBigO_refl (fun n : ℕ => (1/(n:ℝ))^6) atTop).mul
    (coefficient_limit.isBigO_one ℝ)
  simp only [mul_one] at h
  apply h.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [exact_remainder hn]
  ring

theorem finite_limit : Tendsto (fun n => sum n - bulk n) atTop (𝓝 (-1/12)) := by
  have hn : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ha : Tendsto approximation atTop (𝓝 (-1/12)) := by
    have hq := (tendsto_const_nhds (x:=(-1/12:ℝ))).sub
      ((tendsto_const_nhds (x:=π^2/720)).mul (hn.pow 2))
    have hh := hq.sub ((tendsto_const_nhds (x:=π^4/30240)).mul (hn.pow 4))
    simp only [zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 4 ≠ 0),mul_zero,sub_zero] at hh
    apply hh.congr
    intro n
    unfold approximation
    ring
  have hlim := ha.add ((hn.pow 6).mul coefficient_limit)
  simp only [zero_pow (by decide : 6 ≠ 0),zero_mul,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 1] with n hn'
  exact (exact_remainder hn').symm

end Cycle

open MeasureTheory

theorem bulk_integral {t : ℝ} (h : 0 < t) :
    (∫ x : ℝ in Set.Ioi 0, x*exp (-(t*x))) = 1/t^2 := by
  have ht := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ) < 2) h
  have hg : Real.Gamma 2 = 1 := by simp
  rw [hg] at ht
  norm_num [Real.rpow_two,div_pow] at ht ⊢
  exact ht

theorem weighted_difference :
    Tendsto (fun t : ℝ => (∑' n : ℕ, (n:ℝ) * exp (-t)^n) -
      ∫ x : ℝ in Set.Ioi 0, x*exp (-(t*x))) (𝓝[>] 0) (𝓝 (-1/12)) := by
  apply finite_limits.2.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(weighted ht).tsum_eq,bulk_integral ht]

theorem distinct_subtractions :
    Tendsto (fun n => Cycle.sum n - Cycle.bulk n) atTop (𝓝 (-1/12)) ∧
    Tendsto (fun t => S t - 1/t^2) (𝓝[>] 0) (𝓝 (-1/12)) ∧
    Tendsto (fun t => deriv G t + 1/t^2) (𝓝[>] 0) (𝓝 (1/12)) ∧
    Tendsto (fun t => -deriv shifted t - 1/t^2) (𝓝[>] 0) (𝓝 (1/24)) :=
  ⟨Cycle.finite_limit,finite_limits.2,finite_limits.1,shifted_limit⟩

end TriOctagon.OriginsProbe
