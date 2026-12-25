module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.FieldSimp

/-! Equations (18)–(19). The zero mode contributes zero, so the range
over k starts at zero. The bulk uses the same sine dispersion. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real


namespace Cycle
open Finset

def angle (n : ℕ) := π/(2*n)
def sum (n : ℕ) := (n:ℝ)/(2*π) * ∑ k ∈ range n, sin (π/n*k)
def bulk (n : ℕ) := (n:ℝ)/(2*π) * ∫ x in (0:ℝ)..n, sin (π/n*x)

variable {n : ℕ}

theorem interior (h : 1 < n) : 0 < angle n ∧ angle n < π/2 := by
  have hn : (1:ℝ) < n := by exact_mod_cast h
  unfold angle
  constructor
  · positivity
  · apply div_lt_div_of_pos_left pi_pos (by norm_num)
    linarith

theorem above_zero (h : 1 < n) : 0 < sin (angle n) :=
  sin_pos_of_pos_of_lt_pi (interior h).1 (by linarith [(interior h).2,pi_pos])

theorem sum_eq (h : 1 < n) :
    sum n = n/(2*π) * (cos (angle n)/sin (angle n)) := by
  have hn : (1:ℝ) < n := by exact_mod_cast h
  have hs := Real.sin_mul_sum_sin n (π/n) 0
  simp only [add_zero] at hs
  rw [show π/n/2 = angle n by unfold angle; ring,
      show (n:ℝ)*(π/n)/2 = π/2 by field_simp,
      show ((n:ℝ)-1)*(π/n)/2 = π/2 - angle n by unfold angle; field_simp,
      sin_pi_div_two,sin_pi_div_two_sub,one_mul] at hs
  unfold sum
  congr 1
  exact (eq_div_iff (above_zero h).ne').mpr (by rwa [mul_comm])

theorem bulk_eq (h : 1 < n) : bulk n = (n:ℝ)^2/π^2 := by
  have hn : (1:ℝ) < n := by exact_mod_cast h
  have hp := pi_pos
  rw [bulk,intervalIntegral.integral_comp_mul_left sin (by positivity : π/n ≠ 0),
    mul_zero,div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),integral_sin,cos_zero,cos_pi,
    smul_eq_mul]
  field_simp
  ring

theorem deficit (h : 1 < n) : 0 < sum n ∧ sum n < bulk n := by
  have h₁ := (interior h).1
  have h₂ := (interior h).2
  have hs := above_zero h
  have hc := cos_pos_of_mem_Ioo (show angle n ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos],h₂⟩)
  have htan := Real.lt_tan h₁ h₂
  rw [tan_eq_sin_div_cos,lt_div_iff₀ hc] at htan
  have hn : (1:ℝ) < n := by exact_mod_cast h
  have hp := pi_pos
  rw [sum_eq h,bulk_eq h]
  refine ⟨by positivity,?_⟩
  have ht : cos (angle n) / sin (angle n) < 1 / angle n := by
    rw [div_lt_div_iff₀ hs h₁]
    linarith
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left ht (by positivity : 0 < (n:ℝ)/(2*π)))
  unfold angle
  field_simp

end Cycle

end TriOctagon.OriginsProbe
