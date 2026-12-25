module

public import TriOctagon.SpeedAccount
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! SIM04 component slopes and the signed radial derivative used by SIM05. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

def slope (x : ℝ) := (b x - x/(1+x))/(b x)^2
def posD (x : ℝ) := x / b x
def theta (x : ℝ) := slope x / b x
def phi (z : ℝ) := z / (b (Real.sqrt z))^2

theorem b_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : b x ≤ b y :=
  add_le_add_right (Real.log_le_log (by positivity) (by linarith)) _

private theorem b_lower {x : ℝ} (hx : 0 ≤ x) : 1+x/(1+x) ≤ b x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+x)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have he : x/(1+x) = 1-(1+x)⁻¹ := by field_simp; ring
  unfold b
  linarith

theorem slope_pos {x : ℝ} (hx : 0 ≤ x) : 0 < slope x :=
  div_pos (by linarith [b_lower hx]) (pow_pos (b_pos hx) 2)

theorem slope_le_one {x : ℝ} (hx : 0 ≤ x) : slope x ≤ 1 := by
  rw [slope,div_le_iff₀ (pow_pos (b_pos hx) 2)]
  nlinarith [b_one hx,show 0 ≤ x/(1+x) by positivity]

theorem slope_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : slope y ≤ slope x := by
  have hy := hx.trans h
  have hd : x/(1+x) ≤ y/(1+y) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hm : 2*(x/(1+x)) ≤ b x := by
    have hp : x/(1+x) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith [b_lower hx]
  have hh := b_mono hx h
  have hl : 0 ≤ b x*b y - x/(1+x)*(b x+b y) := by
    linarith only [mul_le_mul_of_nonneg_right hm (b_pos hy).le,
      mul_le_mul_of_nonneg_right (hm.trans hh) (b_pos hx).le]
  rw [slope,slope,div_le_div_iff₀ (pow_pos (b_pos hy) 2) (pow_pos (b_pos hx) 2)]
  linarith only [mul_nonneg (sub_nonneg.mpr hh) hl,mul_le_mul_of_nonneg_right hd (sq_nonneg (b x))]

theorem theta_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : theta y ≤ theta x := by
  rw [theta,theta,div_le_div_iff₀ (b_pos (hx.trans h)) (b_pos hx)]
  exact mul_le_mul (slope_anti hx h) (b_mono hx h) (b_pos hx).le (slope_pos hx).le

theorem b_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt b (1/(1+x)) x := by
  exact (((hasDerivAt_id' x).const_add (1:ℝ)).log (by dsimp; positivity)).const_add (1:ℝ)

theorem posD_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt posD (slope x) x := by
  apply ((hasDerivAt_id' x).div (b_deriv hx) (b_pos hx).ne').congr_deriv
  unfold slope
  ring

theorem phi_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt phi (theta (Real.sqrt x)) x := by
  have hs := (hasDerivAt_id' x).sqrt hx.ne'
  have hb := b_deriv (Real.sqrt_nonneg x)
  have hp := b_pos (Real.sqrt_nonneg x)
  have hr := Real.sqrt_pos.mpr hx
  apply ((hasDerivAt_id' x).div (((hb.comp x hs).pow 2)) (pow_ne_zero 2 hp.ne')).congr_deriv
  norm_num [Function.comp_apply,Pi.pow_apply,theta,slope]
  field_simp
  rw [← Real.sq_sqrt hx.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring

theorem secant {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    slope y*(y-x) ≤ posD y-posD x ∧ posD y-posD x ≤ slope x*(y-x) := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  have hc : ContinuousOn posD (Set.Icc x y) :=
    fun t ht => (posD_deriv (hx.trans ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope posD slope hlt hc
    (fun t ht => posD_deriv (hx.trans ht.1.le))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (slope_anti (hx.trans ht.1.le) ht.2.le) (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right (slope_anti hx ht.1.le) (sub_nonneg.mpr h)⟩

theorem phi_secant {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    theta (Real.sqrt y)*(y-x) ≤ phi y-phi x ∧ phi y-phi x ≤ theta (Real.sqrt x)*(y-x) := by
  rcases h.eq_or_lt with rfl|hlt
  · simp
  have hc : ContinuousOn phi (Set.Icc x y) := by
    intro z hz
    have hb := (b_deriv (Real.sqrt_nonneg z)).continuousAt.comp
      (Real.continuous_sqrt.continuousAt (x := z))
    exact (continuousAt_id.div (hb.pow 2) (pow_ne_zero 2 (b_pos (Real.sqrt_nonneg z)).ne')).continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope phi (fun u => theta (Real.sqrt u)) hlt hc
    (fun t ht => phi_deriv (hx.trans_lt ht.1))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right (theta_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht.2.le))
      (sub_nonneg.mpr h),
    mul_le_mul_of_nonneg_right (theta_anti (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ht.1.le))
      (sub_nonneg.mpr h)⟩

end TriOctagon.Speed
