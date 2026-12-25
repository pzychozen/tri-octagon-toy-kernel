module

public import TriOctagon.FadingLimit
public import TriOctagon.ReturnData
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! CA04 clipping and off-axis branch for every surface initial condition,
including arbitrary repetition with the prescribed forcing schedule. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnSurface
open Fading Real Set

theorem envelope2 {t : ℝ} (ht : 0 ≤ t) :
    2 * exp (-t/2) + exp (-3*t/10)*t ≤ 2 := by
  let f := fun x : ℝ => 2 * exp (-x/2) + exp (-3*x/10)*x
  have d (x : ℝ) : HasDerivAt f
      ((1-3*x/10)*exp (-3*x/10)-exp (-x/2)) x := by
    have h := hasDerivAt_id' x
    unfold f
    convert (((h.neg.div_const 2).exp).const_mul 2).add
      ((((h.const_mul (-3)).div_const 10).exp).mul h) using 1
    simp only [Pi.neg_apply]
    ring
  have ha : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (d x).continuousAt).continuousOn
      (show Differentiable ℝ f from fun x => (d x).differentiableAt).differentiableOn
    intro x hx
    have h : 0 ≤ x := interior_subset hx
    have he : 1 - 3*x/10 ≤ exp (-x/5) := by linarith [add_one_le_exp (-x/5)]
    rw [(d x).deriv, sub_nonpos]
    apply (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
    rw [← exp_add, show -x/5 + -3*x/10 = -x/2 by ring]
  simpa [f] using ha (show (0:ℝ) ∈ Ici 0 from le_rfl) ht ht

theorem envelope45 {t : ℝ} (ht : 0 ≤ t) : |H t| ≤ 9/2 := by
  have h₁ := mul_le_of_le_one_right
    (show 0 ≤ 2*exp (-t/2) by positivity) (abs_cos_le_one t)
  have h₂ := mul_le_mul_of_nonneg_left (abs_sin_le_abs (x:=t)) (exp_pos (-3*t/10)).le
  rw [abs_of_nonneg ht] at h₂
  have h₃ : exp (-7*t/10) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h₄ : exp (-2*t/5) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  unfold H
  refine (abs_add_le _ _).trans ?_
  refine le_trans (add_le_add_left (abs_add_le _ _) _) ?_
  refine le_trans (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) ?_
  rw [abs_mul,abs_mul (exp _),abs_of_pos (by positivity : 0 < 2*exp (-t/2)),
    abs_of_pos (exp_pos _),abs_of_pos (show 0 < 3/2*exp (-7*t/10) by positivity),
    abs_of_pos (exp_pos _)]
  linarith [envelope2 ht]

theorem unclipped {p : Point} (hp : On p) (n : ℕ) :
    length (kick (1/32) p n) ≤ 81/256 ∧ coefficient (kick (1/32) p n) = 1 ∧
    1199/2560 ≤ ‖(p + delta (1/32) p n).1‖ ∧ On (advance (1/32) n p) := by
  have hq : length (kick (1/32) p n) ≤ 81/256 := by
    have h₁ : length (torque p) ≤ 9/4 :=
      (torque_le p).trans (by nlinarith [hp.2, show 0 ≤ length p from norm_nonneg _])
    rw [kick,scale_length,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/32)]
    have h₂ := mul_le_mul_of_nonneg_left (envelope45 (by positivity : 0 ≤ (n:ℝ)/10))
      (by norm_num : (0:ℝ) ≤ 1/32)
    exact (mul_le_mul h₂ h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have h₀ : 0 ≤ length (kick (1/32) p n) := norm_nonneg _
  have hc : coefficient (kick (1/32) p n) = 1 := by
    unfold coefficient
    apply min_eq_left
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  have hm := (radial_le _).trans (delta_le (1/32) p n).2
  have hn := norm_sub_norm_le p.1 (-(delta (1/32) p n).1)
  rw [norm_neg,sub_neg_eq_add] at hn
  have hr : 1199/2560 ≤ ‖(p + delta (1/32) p n).1‖ := by
    rw [Prod.fst_add]
    linarith [hp.1]
  exact ⟨hq,hc,hr,(remap_props (p:=p+delta (1/32) p n) (by linarith)).1⟩

def run (p : Point) : ℕ → Point
  | 0 => p
  | n+1 => advance (1/32) (n%800) (run p n)

theorem surface {p : Point} (hp : On p) (n : ℕ) : On (run p n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact (unclipped ih (n%800)).2.2.2

theorem all_blocks {p : Point} (hp : On p) (n : ℕ) :
    let x := run p n
    let j := n%800
    1199/2560 ≤ ‖(x + delta (1/32) x j).1‖ ∧
    run p (n+1) = remap (x + (H (j/10)/320) • torque x) := by
  dsimp only
  have h := unclipped (surface hp n) (n%800)
  refine ⟨h.2.2.1,?_⟩
  rw [run,advance,delta,h.2.1,kick,smul_smul]
  congr 3
  ring

end TriOctagon.ReturnSurface
