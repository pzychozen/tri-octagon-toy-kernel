module

public import TriOctagon.D1Differential

/-! Injectivity of the full D1 border by elimination. No sign or
stability restriction on transverse eigenvectors is imposed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift
open scoped Real ComplexConjugate

theorem plus2 (i : Site) : i+1+1 = i-1 := by revert i; decide
theorem minus2 (i : Site) : i-1-1 = i+1 := by revert i; decide

theorem neighbors (x : Vec) (i : Site) :
    x i + x (i+1) + x (i-1) = ∑ j, x j := by
  rw [NormalForms.sum3]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl
  · rfl
  · change x 1+x 2+x 0 = _
    ring
  · change x 2+x 0+x 1 = _
    ring

theorem border_parts {y : Unknown} {h : ℝ} (he : border h y = 0) (i : Site) :
    10*(y.1 i).re + (y.1 (i+1)).re + (y.1 (i-1)).re +
      √3*((y.1 (i+1)).im-(y.1 (i-1)).im) = 0 ∧
    (da y.1 i).im + dd (dp h y.1) i - y.2 = 0 := by
  have hu := congrFun (congrArg Prod.fst he) i
  have hr := congrArg Complex.re hu
  have hi := congrArg Complex.im hu
  simp [border] at hr hi
  constructor
  · simp [da,ζ,div_eq_mul_inv] at hr
    linear_combination -12*hr
  · linarith

theorem phase_row {y : Unknown} {h : ℝ} (he : border h y = 0) (i : Site) :
    9*(y.1 i).re + √3*((y.1 (i+1)).im-(y.1 (i-1)).im) = 0 := by
  have hp := (border_parts he (i+1)).1
  have hm := (border_parts he (i-1)).1
  rw [plus2,add_sub_cancel_right] at hp
  rw [minus2,sub_add_cancel] at hm
  linarith only [hp,hm,(border_parts he i).1]

theorem gauge_zero {y : Unknown} {h : ℝ} (he : border h y = 0) (i : Site) :
    (y.1 i).im + (y.1 (i+1)).im + (y.1 (i-1)).im = 0 := by
  have hv := congrArg Prod.snd he
  simp only [border,Prod.snd_zero] at hv
  rw [neighbors (fun j => (y.1 j).im)]
  linarith

theorem da_phase {y : Unknown} {h : ℝ} (he : border h y = 0) (i : Site) :
    (da y.1 i).im = (y.1 i).im / 3 := by
  have hp := phase_row he (i+1)
  have hm := phase_row he (i-1)
  rw [plus2,add_sub_cancel_right] at hp
  rw [minus2,sub_add_cancel] at hm
  have ha : √3*((y.1 (i+1)).re-(y.1 (i-1)).re) = (y.1 i).im := by
    have hv : √3*(9*((y.1 (i+1)).re-(y.1 (i-1)).re)) + (√3)^2*
        ((y.1 (i-1)).im + (y.1 (i+1)).im - 2*(y.1 i).im) = 0 := by
      linear_combination √3*hp - √3*hm
    rw [Real.sq_sqrt (by norm_num)] at hv
    linarith [gauge_zero he i]
  simp [da,ζ,div_eq_mul_inv]
  linarith only [ha,gauge_zero he i]

theorem phase_force {y : Unknown} {h : ℝ} (he : border h y = 0) (i : Site) :
    (1-3*h)*(y.1 i).im = 30*y.2 := by
  have hi := (border_parts he i).2
  simp only [dd,dp,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,da_phase he] at hi
  linear_combination 30*hi - (3+h)*gauge_zero he i

theorem border_injective {h : ℝ} (hh : h < 1/3) {y : Unknown} (he : border h y = 0) :
    y = 0 := by
  have hν : y.2 = 0 := by
    have hv := gauge_zero he 0
    have hu := congrArg (fun t => (1-3*h)*t) hv
    linarith only [hu,phase_force he 0,phase_force he (0+1),phase_force he (0-1)]
  have hz (i : Site) : (y.1 i).im = 0 := by
    have hu := phase_force he i
    rw [hν,mul_zero] at hu
    exact (mul_eq_zero.mp hu).resolve_left (by linarith)
  refine Prod.ext (funext fun i => Complex.ext ?_ (hz i)) hν
  have hr := phase_row he i
  rw [hz,hz,sub_self,mul_zero,add_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_left (by norm_num)

theorem pack_inj {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {R : P → Y → Y} {p : P}
    (hd : ContDiffAt ℝ ⊤ (pack R) (p,0))
    (hb : ∀ y, HasDerivAt (fun t : ℝ => R p (t • y)) 0 0 → y = 0)
    (v : P × Y) (h : fderiv ℝ (pack R) (p,0) v = 0) : v = 0 := by
  have hp : HasDerivAt (fun t : ℝ => (p,(0:Y)) + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (p,(0:Y)))
  have hu := (hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp
    (by simp)
  rw [h] at hu
  have hm := (ContinuousLinearMap.fst ℝ P Y).hasFDerivAt.comp_hasDerivAt 0 hu
  have hf : HasDerivAt (fun t : ℝ => p + t • v.1) v.1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add p)
  have h₁ : v.1 = 0 := hf.unique hm
  have hn := (ContinuousLinearMap.snd ℝ P Y).hasFDerivAt.comp_hasDerivAt 0 hu
  refine Prod.ext h₁ (hb v.2 ?_)
  simpa [pack,Function.comp_def,h₁] using hn

theorem implicit_root {h : ℝ} (hh : h < 1/3) :
    ∃ y, Germ residual (h,0) y := by
  refine local_root (solution_zero h) (smooth h) (pack_inj (smooth h) ?_)
  intro y hd
  exact border_injective hh ((directional h y).unique hd)

end TriOctagon.D1
