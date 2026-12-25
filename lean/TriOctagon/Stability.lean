module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! Phase Bridge III §§4–5. Start from the supplied transverse polynomial.
The result classifies its roots, with no assertion of nonlinear criticality. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Stability

def q (τ D : ℝ) (z : ℂ) : ℂ := z^2 - τ*z + D
def poly (τ D j : ℝ) (z : ℂ) : ℂ := (q τ D z)^2 + (j:ℂ)^2
def Stable (τ D j : ℝ) : Prop := ∀ z, poly τ D j z = 0 → z.re < 0

variable {τ D j : ℝ} {z : ℂ}

theorem factors : poly τ D j z = 0 ↔
    q τ D z = (j:ℂ)*Complex.I ∨ q τ D z = -((j:ℂ)*Complex.I) := by
  have he : poly τ D j z =
      (q τ D z - j*Complex.I)*(q τ D z + j*Complex.I) := by
    rw [mul_comm (q τ D z - _), ← sq_sub_sq, mul_pow, Complex.I_sq]
    unfold poly
    ring
  rw [he, mul_eq_zero, sub_eq_zero, eq_neg_iff_add_eq_zero]

theorem root_exists (τ D j : ℝ) : ∃ z, poly τ D j z = 0 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    ((τ:ℂ)^2 - 4*((D:ℂ) - j*Complex.I)) (by decide : 0 < (2:ℕ))
  refine ⟨((τ:ℂ)+w)/2, factors.mpr (Or.inl ?_)⟩
  unfold q
  linear_combination hw / 4

theorem partner (h : poly τ D j z = 0) : poly τ D j ((τ:ℂ)-z) = 0 := by
  have he : q τ D ((τ:ℂ)-z) = q τ D z := by unfold q; ring
  rwa [poly, he]

theorem coordinates (h : poly τ D j z = 0) :
    z.im^2 = z.re^2 - τ*z.re + D ∧ j^2 = (2*z.re-τ)^2 * z.im^2 := by
  rcases factors.mp h with e | e <;>
    have hr := congrArg Complex.re e <;> have hi := congrArg Complex.im e <;>
    simp [q,pow_two] at hr hi
  · exact ⟨by linarith, by rw [← hi]; ring⟩
  · have hh : j = -(2*z.re-τ)*z.im := by linarith
    exact ⟨by linarith, by rw [hh]; ring⟩

theorem threshold_identity (h : poly τ D j z = 0) :
    j^2 - τ^2 * D = z.re * (z.re - τ) * ((2*z.re-τ)^2 + 4*D) := by
  obtain ⟨hy,hj⟩ := coordinates h
  rw [hj,hy]
  ring

theorem stable_iff (ht : τ < 0) (hd : 0 < D) :
    Stable τ D j ↔ j^2 < τ^2 * D := by
  constructor
  · intro hs
    obtain ⟨w,hw⟩ := root_exists τ D j
    have hn := hs w hw
    have hp := hs _ (partner hw)
    rw [Complex.sub_re, Complex.ofReal_re] at hp
    rw [← sub_neg, threshold_identity hw]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by linarith)) (by positivity)
  · intro hj w hw
    by_contra! hn
    have hp : 0 ≤ w.re*(w.re-τ)*((2*w.re-τ)^2 + 4*D) :=
      mul_nonneg (mul_nonneg hn (by linarith)) (by positivity)
    rw [← threshold_identity hw] at hp
    linarith

theorem unstable_iff (ht : τ < 0) (hd : 0 < D) :
    (∃ w, poly τ D j w = 0 ∧ 0 < w.re) ↔ τ^2 * D < j^2 := by
  constructor
  · rintro ⟨w,hw,hp⟩
    rw [← sub_pos, threshold_identity hw]
    exact mul_pos (mul_pos hp (by linarith)) (by positivity)
  · intro hj
    obtain ⟨w,hw⟩ := root_exists τ D j
    by_cases hp : 0 < w.re
    · exact ⟨w,hw,hp⟩
    refine ⟨_, partner hw, ?_⟩
    rw [Complex.sub_re, Complex.ofReal_re]
    by_contra! hn
    have hnp : w.re*(w.re-τ)*((2*w.re-τ)^2 + 4*D) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (by linarith)) (by positivity)
    rw [← threshold_identity hw] at hnp
    linarith

theorem neutral_iff (ht : τ < 0) (hd : 0 < D) :
    (∃ w, poly τ D j w = 0 ∧ w.re = 0) ↔ j^2 = τ^2*D := by
  constructor
  · rintro ⟨w,hw,hz⟩
    rw [← sub_eq_zero,threshold_identity hw,hz]
    ring
  · intro he
    have hf : ¬ Stable τ D j := by rw [stable_iff ht hd, he]; exact lt_irrefl _
    unfold Stable at hf
    push Not at hf
    obtain ⟨w,hw,hn⟩ := hf
    refine ⟨w,hw, le_antisymm (le_of_not_gt ?_) hn⟩
    intro hp
    exact (ne_of_gt ((unstable_iff ht hd).mp ⟨w,hw,hp⟩)) he

/-- For ε = g = K = 1, k = 6, r² = 3, the supplied block has τ = −12 and D = 63/2. -/
theorem fixture (α : ℝ) :
    Stable (-12) (63/2) (9*α/2) ↔ |α| < 4 * Real.sqrt 14 := by
  rw [stable_iff (by norm_num) (by norm_num)]
  have hr : 0 < 4 * Real.sqrt 14 := by positivity
  rw [← sq_lt_sq₀ (abs_nonneg _) hr.le, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> intro h <;> linarith

theorem frequency (hj : poly (-12) (63/2) j z = 0) (hz : z.re = 0) :
    |z.im| = 3 * Real.sqrt 14 / 2 := by
  have h := (coordinates hj).1
  rw [hz] at h
  rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num)]
  linarith

end TriOctagon.Stability
