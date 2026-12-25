module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Certified rotor enclosures for a single small real turn, in radians.
The errors use the next omitted term in an alternating series. -/
@[expose] public section
noncomputable section

namespace TriOctagon.SmallRotor

variable {x : ℝ}

theorem sine (hx : |x| ≤ 1/150) :
    |Real.sin x - (x - x^3/6)| ≤ 1/10^12 := by
  have h := Real.abs_sin_sub_sum_range_le (hx.trans (by norm_num)) 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine le_trans ?_ (show |x|^5/120 ≤ 1/10^12 from ?_)
  · convert h using 1
    congr 2
    ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 5)
      (by norm_num : (0:ℝ) ≤ 120)).trans (by norm_num)

theorem cosine (hx : |x| ≤ 1/150) :
    |Real.cos x - (1 - x^2/2 + x^4/24)| ≤ 1/10^12 := by
  have h := Real.abs_cos_sub_sum_range_le (hx.trans (by norm_num)) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine le_trans ?_ (show |x|^6/720 ≤ 1/10^12 from ?_)
  · convert h using 1
    congr 2
    ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 6)
      (by norm_num : (0:ℝ) ≤ 720)).trans (by norm_num)

theorem sine7_sharp (hx : |x| ≤ 1/150) :
    |Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040)| ≤ 1/10^25 := by
  have h := Real.abs_sin_sub_sum_range_le (hx.trans (by norm_num)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine le_trans ?_ (show |x|^9/362880 ≤ 1/10^25 from ?_)
  · convert h using 1
    congr 2
    ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 9)
      (by norm_num : (0:ℝ) ≤ 362880)).trans (by norm_num)

theorem cosine6_sharp (hx : |x| ≤ 1/150) :
    |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720)| ≤ 1/10^22 := by
  have h := Real.abs_cos_sub_sum_range_le (hx.trans (by norm_num)) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  refine le_trans ?_ (show |x|^8/40320 ≤ 1/10^22 from ?_)
  · convert h using 1
    congr 2
    ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 8)
      (by norm_num : (0:ℝ) ≤ 40320)).trans (by norm_num)

theorem sine7 (hx : |x| ≤ 1/150) :
    |Real.sin x - (x - x^3/6 + x^5/120 - x^7/5040)| ≤ 1/10^18 :=
  (sine7_sharp hx).trans (by norm_num)

theorem cosine6 (hx : |x| ≤ 1/150) :
    |Real.cos x - (1 - x^2/2 + x^4/24 - x^6/720)| ≤ 1/10^18 :=
  (cosine6_sharp hx).trans (by norm_num)

end TriOctagon.SmallRotor
