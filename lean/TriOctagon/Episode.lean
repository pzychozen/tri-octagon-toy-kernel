module

public import TriOctagon.CarrierWork
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A forced estimate for the continuous exchange certificates

Compare the norm against a differentiable majorant. A regularized norm
avoids a differentiability hypothesis at a zero of the trajectory.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Episode

open Set Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem compare {l t : ℝ} {v d : ℝ → E} {F B : ℝ → ℝ}
    (ht : l ≤ t)
    (hv : ∀ s, HasDerivAt v (d s) s)
    (hF : ∀ s ∈ Icc l t, HasDerivAt F (B s) s)
    (hB : ∀ s ∈ Icc l t, 0 ≤ B s)
    (hw : ∀ s ∈ Icc l t, ⟪v s,d s⟫ ≤ ‖v s‖ * B s) :
    ‖v t‖ ≤ ‖v l‖ + (F t - F l) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let W := fun s => √(‖v s‖^2 + ε^2)
  let D := fun s => (2*⟪v s,d s⟫)/(2*W s) - B s
  have hp (s : ℝ) : 0 < ‖v s‖^2 + ε^2 := by positivity
  have hd (s : ℝ) (hs : s ∈ Icc l t) : HasDerivAt (fun s => W s - F s) (D s) s := by
    simpa [W,D] using! ((((hv s).norm_sq.add_const (ε^2)).sqrt (hp s).ne').sub (hF s hs))
  have hm (s : ℝ) : ‖v s‖ ≤ W s :=
    (Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))
  have ha : AntitoneOn (fun s => W s - F s) (Icc l t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    intro s hs
    have hs' := interior_subset hs
    rw [(hd s hs').deriv]
    apply sub_nonpos.mpr
    apply (div_le_iff₀ (mul_pos (by norm_num) (sqrt_pos.mpr (hp s)))).mpr
    nlinarith [hw s hs',mul_le_mul_of_nonneg_right (hm s) (hB s hs')]
  have he := ha (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h : W l ≤ ‖v l‖ + ε :=
    (sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (v l)]⟩)
  dsimp only at he
  linarith [hm t]

theorem forced {t : ℝ} {v d : ℝ → E} {F B : ℝ → ℝ}
    (ht : 0 ≤ t) (h₀ : v 0 = 0)
    (hv : ∀ s, HasDerivAt v (d s) s)
    (hF : ∀ s, HasDerivAt F (B s) s)
    (hB : ∀ s ∈ Icc 0 t, 0 ≤ B s)
    (hw : ∀ s ∈ Icc 0 t, ⟪v s,d s⟫ ≤ ‖v s‖ * B s) :
    ‖v t‖ ≤ F t - F 0 := by
  simpa [h₀] using compare ht hv (fun s _ => hF s) hB hw

theorem cancellation (u r f : E) (h : ⟪u,r⟫ = 0) :
    ⟪u,r+f⟫ ≤ ‖u‖*‖f‖ := by
  rw [inner_add_right,h,zero_add]
  exact real_inner_le_norm _ _

theorem cos_bound {φ : ℝ} (hφ : 0 < φ) (hm : φ < π/12) :
    19/20 < cos φ ∧ cos φ < 1 := by
  have hp : φ < 3/10 := by linarith [pi_lt_d2]
  have hu := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show φ ≤ π by linarith) hφ
  rw [cos_zero] at hu
  exact ⟨by nlinarith [one_sub_sq_div_two_le_cos (x := φ)],hu⟩

end TriOctagon.Episode
