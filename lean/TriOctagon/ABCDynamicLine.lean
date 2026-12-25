module

public import TriOctagon.ABCDynamicFrame
public import TriOctagon.ABCAnalytic

/-! Differentiating the chart along the correction preimages. The
critical coordinate scales like sqrt(t) and the transverse remainder
like sqrt(t)³. The derivative in ν supplies the missing critical row. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

variable {u : U} {μ : ℝ} {x : V}

theorem chart_diff (u : U) (hm : 0 < μ) (hn : 0 < ν x) :
    DifferentiableAt ℝ (chart u μ) x :=
  (chart_smooth u (s:=fun _ => μ) (v:=id) (p:=x) contDiffAt_const
    contDiffAt_id hm hn).differentiableAt (by simp)

theorem line_through (x v : V) :
    HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem unscale_line (x v : V) (i : I) :
    HasDerivAt (fun s : ℝ => unscale (x+s • v) i) (unscale v i) 0 :=
  (hasDerivAt_pi.mp (line_through x v) i).mul_const (units i)

theorem scale_line (u : U) (μ : ℝ) (hn : 0 < ν x) (w : V) :
    HasDerivAt (fun s : ℝ => t μ (x+s • correction u μ x w))
      (-2*(t μ x)^2*projection u w) 0 := by
  have hl : HasDerivAt (fun s : ℝ => ν (x+s • correction u μ x w))
      (2*μ*projection u w) 0 := by
    have hs := unscale_line x (correction u μ x w) 4
    have he : unscale (correction u μ x w) 4 = 2*μ*projection u w := by
      rw [unscale]
      change 2*μ*projection u w / units 4 * units 4 = _
      exact div_mul_cancel₀ _ (units_pos 4).ne'
    rw [he] at hs
    exact hs
  have h := (hasDerivAt_const (0:ℝ) μ).fun_div hl (by simpa using hn.ne')
  simp only [zero_smul,add_zero,zero_mul] at h
  rw [show -2*(t μ x)^2*projection u w =
      (0-μ*(2*μ*projection u w))/ν x ^ 2 by unfold t; ring]
  exact h

theorem root_line (u : U) (hm : 0 < μ) (hn : 0 < ν x) (w : V) :
    HasDerivAt (fun s : ℝ => Real.sqrt (t μ (x+s • correction u μ x w)))
      (-(Real.sqrt (t μ x))*t μ x*projection u w) 0 := by
  have ht : 0 < t μ x := div_pos hm hn
  have h := (scale_line u μ hn w).sqrt (by simpa using ht.ne')
  simp only [zero_smul,add_zero] at h
  have hr : 0 < Real.sqrt (t μ x) := Real.sqrt_pos.mpr ht
  rw [show -(Real.sqrt (t μ x))*t μ x*projection u w =
      (-2*(t μ x)^2*projection u w)/(2*Real.sqrt (t μ x)) by
      rw [eq_div_iff (by positivity)]
      linear_combination -2*t μ x*projection u w * (Real.sq_sqrt ht.le)]
  exact h

theorem real_line (u : U) (μ : ℝ) (hn : 0 < ν x) (w : V) (i : I) (hi : i.val < 3) :
    HasDerivAt (fun s : ℝ =>
      t μ (x+s • correction u μ x w) * unscale (x+s • correction u μ x w) i)
      (t μ x * w i) 0 := by
  have he : unscale (correction u μ x w) i =
      w i + 2*t μ x*unscale x i*projection u w := by
    rw [unscale,correction,ite_eq_left hi,div_mul_cancel₀ _ (units_pos i).ne']
  have h := (scale_line u μ hn w).mul (unscale_line x (correction u μ x w) i)
  simp only [zero_smul,add_zero,he] at h
  convert h using 1
  ring

theorem transverse_line (u : U) (μ : ℝ) (hn : 0 < ν x) (w : V) :
    HasDerivAt (fun s : ℝ =>
      t μ (x+s • correction u μ x w) * unscale (x+s • correction u μ x w) 3)
      (t μ x * (-transverse u w + t μ x*unscale x 3*projection u w)) 0 := by
  have he : unscale (correction u μ x w) 3 =
      (val u FlipJet.q₂ * w 3 - val u FlipJet.q₁ * w 4) +
       3*t μ x*unscale x 3*projection u w := by
    rw [unscale]
    exact div_mul_cancel₀ _ (units_pos 3).ne'
  have h := (scale_line u μ hn w).mul (unscale_line x (correction u μ x w) 3)
  simp only [zero_smul,add_zero,he] at h
  convert h using 1
  unfold transverse
  ring

end TriOctagon.ABC
