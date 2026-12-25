module

public import TriOctagon.SignedGrid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth global inverse on the January periodic grid

SRG Signed Grid Reachability, §§2–3. This proof uses the sup norm:
P differs from the identity by a globally 34/45-Lipschitz map.
The same bound applies to the derivative of the difference. No
compression, initial-data distribution or schedule enters this claim.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Grid

open SignedGrid
open scoped NNReal ContDiff

abbrev Cell (n m : ℕ) := ZMod n × ZMod m
abbrev Field (n m : ℕ) := Cell n m → ℝ

variable {n m : ℕ}

def L (x : Field n m) (i : Cell n m) : ℝ :=
  x (i.1+1,i.2) + x (i.1-1,i.2) - 2*x i +
    25/9 * (x (i.1,i.2+1) + x (i.1,i.2-1) - 2*x i)

def P (x : Field n m) : Field n m := fun i => x i + (1/20) * L x i + h (x i)

theorem singleton (x : Field 1 1) (i : Cell 1 1) : P x i = x i + h (x i) := by
  have he (j : Cell 1 1) : x j = x i := congrArg x (Subsingleton.elim j i)
  unfold P L
  rw [he (i.1+1,i.2), he (i.1-1,i.2), he (i.1,i.2+1), he (i.1,i.2-1)]
  ring

theorem two_sites (x : Field 1 2) (i : Cell 1 2) : P x i = p (x i) (x (i.1,i.2+1)) := by
  have hp : (i.1+1,i.2) = i := Prod.ext (Subsingleton.elim ..) rfl
  have hm : (i.1-1,i.2) = i := Prod.ext (Subsingleton.elim ..) rfl
  have ht (j : ZMod 2) : j-1 = j+1 := by revert j; decide
  unfold P L
  rw [hp, hm, ht]
  exact stencil _ _

private theorem h_diff {x y : ℝ} (hxy : y ≤ x) : h x - h y ≤ 2/5 * (x-y) := by
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  have hnx := Real.exp_pos (-x)
  have hny := Real.exp_pos (-y)
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(2*(x-y)))) (mul_pos hx hny).le
  have he : Real.exp x * Real.exp (-y) * Real.exp (-(2*(x-y))) =
      Real.exp y * Real.exp (-x) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  rw [he] at h1
  have hd : Real.exp x * Real.exp (-y) ≤
      (Real.exp x + Real.exp (-x)) * (Real.exp y + Real.exp (-y)) :=
    mul_le_mul (le_add_of_nonneg_right hnx.le) (le_add_of_nonneg_left hy.le)
      hny.le (add_nonneg hx.le hnx.le)
  have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hxy)
  unfold h
  rw [Real.tanh_eq, Real.tanh_eq]
  field_simp
  linarith only [h1, h2]

/-- The diagonal term of P − id and the nonlinearity have opposite
increment signs. This estimate preserves the cancellation. -/
theorem diagonal_bound (x y : ℝ) :
    |h x - h y - (17/45)*(x-y)| ≤ (17/45)*|x-y| := by
  rw [abs_le]
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    constructor <;> linarith only [hxy, h_mono hxy, h_diff hxy]
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    constructor <;> linarith only [hxy, h_mono hxy, h_diff hxy]

def residual : ℝ≥0 := ⟨34/45, by norm_num⟩

variable [NeZero n] [NeZero m]

theorem residual_bound (x y : Field n m) :
    ‖P x - P y - (x-y)‖ ≤ (34/45) * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hab (j : Cell n m) : |x j - y j| ≤ ‖x-y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x-y) j
  have h0 := abs_le.mp ((diagonal_bound (x i) (y i)).trans
    (mul_le_mul_of_nonneg_left (hab i) (by norm_num)))
  have h1 := abs_le.mp (hab (i.1+1,i.2))
  have h2 := abs_le.mp (hab (i.1-1,i.2))
  have h3 := abs_le.mp (hab (i.1,i.2+1))
  have h4 := abs_le.mp (hab (i.1,i.2-1))
  simp only [Pi.sub_apply, P, L, Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [h0,h1,h2,h3,h4]

theorem lower_bound (x y : Field n m) :
    (11/45) * ‖x-y‖ ≤ ‖P x - P y‖ := by
  have ht := norm_sub_norm_le (x-y) (P x - P y)
  rw [norm_sub_rev (x - y)] at ht
  linarith only [ht, residual_bound x y]

theorem approx :
    ApproximatesLinearOn (P (n:=n) (m:=m))
      (ContinuousLinearEquiv.refl ℝ (Field n m) : Field n m →L[ℝ] Field n m)
      Set.univ residual := fun x _ y _ => residual_bound x y

theorem small : Subsingleton (Field n m) ∨
    residual < ‖((ContinuousLinearEquiv.refl ℝ (Field n m)).symm :
      Field n m →L[ℝ] Field n m)‖₊⁻¹ := by
  right
  rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
    ContinuousLinearMap.nnNorm_id, inv_one]
  change (34:ℝ)/45 < 1
  norm_num

def homeo : Field n m ≃ₜ Field n m := approx.toHomeomorph P small

theorem bijective : Function.Bijective (P (n:=n) (m:=m)) := homeo.bijective

def inverse (y : Field n m) := homeo.symm y

@[simp] theorem right_inverse (y : Field n m) : P (inverse y) = y := homeo.apply_symm_apply y
@[simp] theorem left_inverse (x : Field n m) : inverse (P x) = x := homeo.symm_apply_apply x

theorem smooth : ContDiff ℝ ∞ (P (n:=n) (m:=m)) := by
  rw [contDiff_pi]
  intro i
  have hc (j : Cell n m) : ContDiff ℝ ∞ (fun x : Field n m => x j) :=
    contDiff_apply ℝ (fun _ => ℝ) j
  have hh : ContDiff ℝ ∞ (fun x : Field n m => h (x i)) := by
    simp only [h, Real.tanh_eq]
    apply ContDiff.div_const
    exact ((hc i).exp.sub (hc i).neg.exp).div ((hc i).exp.add (hc i).neg.exp)
      (fun x => (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne')
  unfold P L
  apply ContDiff.add _ hh
  fun_prop

theorem derivative_bound (x : Field n m) :
    ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ (Field n m)‖ ≤ (34/45 : ℝ) := by
  have hL : LipschitzWith residual (P - (id : Field n m → Field n m)) :=
    lipschitzOnWith_univ.mp approx.lipschitzOnWith
  have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
  rw [fderiv_sub (smooth.differentiable (by simp) x) differentiableAt_id, fderiv_id] at hn
  exact hn

theorem derivative_approx (x : Field n m) :
    ApproximatesLinearOn (fderiv ℝ P x)
      (ContinuousLinearEquiv.refl ℝ (Field n m) : Field n m →L[ℝ] Field n m)
      Set.univ residual := by
  intro a _ b _
  rw [← map_sub]
  exact ContinuousLinearMap.le_of_opNorm_le _ (derivative_bound x) (a-b)

theorem derivative_bijective (x : Field n m) : Function.Bijective (fderiv ℝ P x) :=
  ⟨Set.injOn_univ.mp ((derivative_approx x).injOn small),
    (derivative_approx x).surjective small⟩

def derivativeEquiv (x : Field n m) : Field n m ≃L[ℝ] Field n m :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ P x)
    (LinearMap.ker_eq_bot.mpr (derivative_bijective x).1)
    (LinearMap.range_eq_top.mpr (derivative_bijective x).2)

theorem smooth_inverse : ContDiff ℝ ∞ (inverse (n:=n) (m:=m)) := by
  have hd (x : Field n m) :
      HasFDerivAt (homeo (n:=n) (m:=m)) (derivativeEquiv x : Field n m →L[ℝ] Field n m) x :=
    (smooth.differentiable (by simp) x).hasFDerivAt
  have hs : ContDiff ℝ ∞ (homeo (n:=n) (m:=m)) := smooth (n:=n) (m:=m)
  exact (homeo (n:=n) (m:=m)).contDiff_symm (𝕜:=ℝ) (n:=∞) (f₀':=derivativeEquiv) hd hs

end TriOctagon.Grid
