module

public import TriOctagon.Arc

/-! An oriented determinant/dot-product test that excludes a common
ordinary lift of width π/12, regardless of where the principal cut falls. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ConeExclusion
open Bearings
open scoped Real

theorem exact_tangent : Real.tan (π/12) = 2 - √3 := by
  have hc : 0 < Real.cos (π/12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hc.ne',
    show π/12 = π/4 - π/6 by ring,Real.sin_sub,Real.cos_sub,
    Real.sin_pi_div_four,Real.cos_pi_div_four,Real.sin_pi_div_six,Real.cos_pi_div_six]
  linear_combination (√2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem rational_upper : Real.tan (π/12) < 268/1000 := by
  rw [exact_tangent]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

theorem separation {d : ℝ} (hl : -(π/12) ≤ d) (hu : d ≤ π/12) :
    -268 * Real.cos d ≤ 1000 * Real.sin d := by
  have hd : d ∈ Set.Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have hb : -(π/12) ∈ Set.Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have h := Real.strictMonoOn_tan.monotoneOn hb hd hl
  rw [Real.tan_neg,Real.tan_eq_sin_div_cos d,le_div_iff₀ (Real.cos_pos_of_mem_Ioo hd)] at h
  linarith [mul_le_mul_of_nonneg_right rational_upper.le (Real.cos_pos_of_mem_Ioo hd).le]

theorem coords {z : ℂ} {u : ℝ} (h : Lifted z u) :
    z.re = ‖z‖ * Real.cos u ∧ z.im = ‖z‖ * Real.sin u := by
  constructor
  · simpa only [Complex.re_ofReal_mul,(rotor_coord _).1] using congrArg Complex.re h
  · simpa only [Complex.im_ofReal_mul,(rotor_coord _).2] using congrArg Complex.im h

theorem outside {q : Native.State 3}
    (h : 1000*((q 1).re*(q 2).im-(q 1).im*(q 2).re) <
      -268*((q 1).re*(q 2).re+(q 1).im*(q 2).im)) : ¬ Bearings.Admitted q := by
  intro hq
  obtain ⟨a,ha⟩ := admitted_arc hq
  obtain ⟨s,⟨hs,hs'⟩,h₁⟩ := ha 1
  obtain ⟨t,⟨ht,ht'⟩,h₂⟩ := ha 2
  have hd := separation (d := t-s) (by linarith) (by linarith)
  rw [Real.sin_sub,Real.cos_sub] at hd
  rw [(coords h₁).1,(coords h₁).2,(coords h₂).1,(coords h₂).2] at h
  linarith only [h,mul_le_mul_of_nonneg_left hd (mul_nonneg (norm_nonneg (q 1)) (norm_nonneg (q 2)))]

end TriOctagon.ConeExclusion
