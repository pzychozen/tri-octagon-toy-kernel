module

public import TriOctagon.ConeExclusion

/-! The first-entry review's pairwise determinant and dot product test.
All arguments are ordinary lifts in the open right half-plane. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ConeEntry
open Bearings
open scoped Real ComplexConjugate

def det (z w : ℂ) := z.re*w.im-z.im*w.re
def dot (z w : ℂ) := z.re*w.re+z.im*w.im

theorem threshold : (2679/10000 : ℝ) < Real.tan (π/12) := by
  rw [ConeExclusion.exact_tangent]
  nlinarith [Real.sq_sqrt (x := 3) (by norm_num)]

/-- The right half-plane on both inputs prevents an extra full turn.
The dot product test then puts the relative argument in that same branch. -/
theorem relative {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re)
    (hp : 10000*|det z w| < 2679*dot z w) :
    |w.arg - z.arg| < π/12 := by
  have hd : 0 < dot z w := by linarith [abs_nonneg (det z w)]
  have hr : (conj z*w).re = dot z w := by simp [Complex.mul_re, dot]
  have hi : (conj z*w).im = det z w := by simp [Complex.mul_im, det, sub_eq_add_neg]
  have ha : (conj z*w).arg = w.arg - z.arg := by
    have hn := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))).2
    rw [branch (by simpa using hz) hw, Complex.arg_conj,
      ite_eq_right (by linarith [Real.pi_pos] : z.arg ≠ π)]
    ring
  have hlt : |Real.tan (conj z*w).arg| < Real.tan (π/12) := by
    rw [Complex.tan_arg, hi, hr, abs_div, abs_of_pos hd]
    apply lt_trans _ threshold
    rw [div_lt_iff₀ hd]
    linarith
  have hc := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (show 0 < (conj z*w).re by rw [hr]; exact hd)))
  rw [← ha, abs_lt]
  rw [abs_lt, ← Real.tan_neg] at hlt
  constructor
  · exact (Real.strictMonoOn_tan.lt_iff_lt
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ hc).mp hlt.1
  · exact (Real.strictMonoOn_tan.lt_iff_lt hc
      ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩).mp hlt.2

/-- Choosing the least principal angle realizes a common ordinary interval. -/
theorem inside {q : Native.State 3}
    (hr : ∀ i, (9/10:ℝ)^2 < ‖q i‖^2 ∧ ‖q i‖^2 < (11/10:ℝ)^2 ∧ 0 < (q i).re)
    (hp : ∀ i j, i ≠ j → 10000*|det (q i) (q j)| < 2679*dot (q i) (q j)) :
    Bearings.Admitted q := by
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i => (q i).arg) Finset.univ_nonempty
  refine ⟨(q j).arg,fun i => ?_⟩
  obtain ⟨hl,hu,hi⟩ := hr i
  have hwidth : (q i).arg ≤ (q j).arg + π/12 := by
    by_cases h : j = i
    · rw [h]; linarith [Real.pi_pos]
    · have hs := (abs_lt.mp (relative (hr j).2.2 hi (hp j i h))).2
      linarith
  exact ⟨by nlinarith [norm_nonneg (q i)],by nlinarith [norm_nonneg (q i)],
    (q i).arg,⟨hmin i (Finset.mem_univ i),hwidth⟩,(Complex.norm_mul_exp_arg_mul_I _).symm⟩

end TriOctagon.ConeEntry
