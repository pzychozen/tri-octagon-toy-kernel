module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Three-Way, Appendix C and Figure 4

The variable of the rational family is y = x². The sign convention is −B y
in both polynomials. A plotted coincidence requires both fractions to be
defined. This prevents the field convention for division by zero from
creating spurious intersections. Equation (14) is a separate fixed-point law.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SRGThreeWay

def numerator (A B y : ℝ) := A * y^2 - B * y + 1
def denominator (A B y : ℝ) := y^2 - B * y + A
def F (A B y : ℝ) := numerator A B y / denominator A B y

def Regular (A B y : ℝ) : Prop :=
  numerator A B y ≠ 0 ∧ denominator A B y ≠ 0

def Intersection (A B x : ℝ) : Prop :=
  Regular A B (x^2) ∧ F A B (x^2) = (F A B (x^2))⁻¹

variable {A B y x : ℝ}

theorem reciprocal_pair (hy : y ≠ 0) :
    numerator A B y⁻¹ = denominator A B y / y^2 ∧
    denominator A B y⁻¹ = numerator A B y / y^2 := by
  unfold numerator denominator
  constructor <;> field_simp <;> ring

theorem reciprocal (hy : y ≠ 0) (hr : Regular A B y) :
    Regular A B y⁻¹ ∧ F A B y⁻¹ = (F A B y)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := reciprocal_pair (A := A) (B := B) hy
  unfold Regular F
  rw [h₁, h₂, div_div_div_cancel_right₀ (pow_ne_zero 2 hy), inv_div]
  exact ⟨⟨div_ne_zero hr.2 (pow_ne_zero 2 hy), div_ne_zero hr.1 (pow_ne_zero 2 hy)⟩, rfl⟩

theorem reciprocal_quartic (hx : x ≠ 0) (hr : Regular A B (x^2)) :
    F A B ((x⁻¹)^2) = (F A B (x^2))⁻¹ := by
  rw [inv_pow]
  exact (reciprocal (pow_ne_zero 2 hx) hr).2

theorem difference (A B y : ℝ) :
    numerator A B y - denominator A B y = (A - 1) * (y - 1) * (y + 1) := by
  unfold numerator denominator
  ring

/-- For nonnegative inputs only the upper bound on B is needed. -/
theorem sum_pos (hA : 1 < A) (hB : B < A + 1) (hy : 0 ≤ y) :
    0 < numerator A B y + denominator A B y := by
  unfold numerator denominator
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    linarith
  · have ha : 0 < A + 1 := by linarith
    nlinarith only [mul_nonneg ha.le (sq_nonneg (y-1)), mul_pos (sub_pos.mpr hB) h]

theorem no_negative_level (hA : 1 < A) (hB : B < A + 1) (hy : 0 ≤ y)
    (hd : denominator A B y ≠ 0) : F A B y ≠ -1 := by
  intro he
  have e := (div_eq_iff hd).mp he
  linarith [sum_pos hA hB hy]

theorem positive_level_iff (hA : 1 < A) (hd : denominator A B (x^2) ≠ 0) :
    F A B (x^2) = 1 ↔ x = 1 ∨ x = -1 := by
  rw [F, div_eq_iff hd, one_mul, ← sub_eq_zero, difference]
  have hp : x^2 + 1 ≠ 0 := by nlinarith [sq_nonneg x]
  have ha : A - 1 ≠ 0 := (sub_pos.mpr hA).ne'
  rw [show x^2 - 1 = (x - 1) * (x + 1) by ring]
  simp only [mul_eq_zero, hp, ha, false_or, or_false, sub_eq_zero, add_eq_zero_iff_eq_neg]

theorem self_inverse_iff (u : ℝ) : u = u⁻¹ ↔ u = 0 ∨ u = 1 ∨ u = -1 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [← one_div, eq_div_iff hu, or_iff_right hu, ← sub_eq_zero,
    show u*u - 1 = (u-1)*(u+1) by ring, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- For the stated family the plotted coincidences are exactly the two
abscissas ±1, both on the positive level. -/
theorem intersection_iff (hA : 1 < A) (hB : B < A + 1) :
    Intersection A B x ↔ x = 1 ∨ x = -1 := by
  constructor
  · rintro ⟨hr, he⟩
    rcases (self_inverse_iff _).mp he with h | h | h
    · exact (div_ne_zero hr.1 hr.2 h).elim
    · exact (positive_level_iff hA hr.2).mp h
    · exact (no_negative_level hA hB (sq_nonneg x) hr.2 h).elim
  · intro h
    have hx : x^2 = 1 := by rcases h with rfl | rfl <;> norm_num
    have hr : Regular A B (x^2) := by
      rw [hx]
      unfold Regular numerator denominator
      constructor <;> linarith
    exact ⟨hr, by rw [(positive_level_iff hA hr.2).mpr h, inv_one]⟩

theorem integer_plot (x : ℝ) : Intersection 9 9 x ↔ x = 1 ∨ x = -1 :=
  intersection_iff (by norm_num) (by norm_num)

theorem transcendental_plot (x : ℝ) :
    Intersection Real.pi (Real.exp 1) x ↔ x = 1 ∨ x = -1 :=
  intersection_iff (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_gt_three, Real.exp_one_lt_three])

/-- At the excluded coefficient both polynomials vanish at y = 1.
The common factor cancels away from the excluded point. -/
theorem common_factor (A y : ℝ) :
    numerator A (A + 1) y = (y - 1) * (A*y - 1) ∧
    denominator A (A + 1) y = (y - 1) * (y - A) := by
  unfold numerator denominator
  constructor <;> ring

theorem cancel_common (A : ℝ) (hy : y ≠ 1) :
    F A (A + 1) y = (A*y - 1) / (y - A) := by
  rw [F, (common_factor A y).1, (common_factor A y).2,
    mul_div_mul_left _ _ (sub_ne_zero.mpr hy)]

/-- The rational expression after cancellation evaluates to −1 at the hole.
The original two quotients are undefined there. -/
theorem common_hole (hA : 1 < A) :
    ¬ Regular A (A + 1) 1 ∧ (A*1 - 1) / (1 - A) = -1 := by
  constructor
  · intro hr
    exact hr.1 (by rw [(common_factor A 1).1]; ring)
  · rw [div_eq_iff (sub_ne_zero.mpr hA.ne)]
    ring

/-- The scalar tanh equation (14) cannot have a finite-parameter solution
at either endpoint, even if the two quartic plots coincide there. -/
theorem fixed_inside {Γ u : ℝ} (h : u = Real.tanh (Γ*u)) : |u| < 1 :=
  h.symm ▸ Real.abs_tanh_lt_one (Γ*u)

theorem fixed_excludes_endpoints {Γ u : ℝ} (h : u = Real.tanh (Γ*u)) :
    u ≠ 1 ∧ u ≠ -1 := by
  obtain ⟨lo, hi⟩ := abs_lt.mp (fixed_inside h)
  exact ⟨hi.ne, lo.ne'⟩

/-- Cayley's coordinate on a positive ratio or on the map output. -/
def cayley (u : ℝ) := (u - 1) / (u + 1)

def readoutDen (A B z : ℝ) := (A + 1 - B) + (A + 1 + B) * z^2

theorem readoutDen_pos (hA : 1 < A) (hB : B < A + 1) (hy : 0 ≤ y) :
    0 < readoutDen A B (cayley y) := by
  have hp : 0 < y + 1 := by linarith
  have e : readoutDen A B (cayley y) * (y+1)^2 =
      2 * (numerator A B y + denominator A B y) := by
    unfold readoutDen cayley numerator denominator
    field_simp
    ring
  have hprod := mul_pos (by norm_num : (0:ℝ) < 2) (sum_pos hA hB hy)
  rw [← e] at hprod
  exact pos_of_mul_pos_left hprod (sq_nonneg _)

theorem cayley_transform (hA : 1 < A) (hB : B < A + 1) (hy : 0 ≤ y)
    (hd : denominator A B y ≠ 0) :
    cayley (F A B y) = 2 * (A - 1) * cayley y / readoutDen A B (cayley y) := by
  have h₁ : F A B y - 1 = (numerator A B y - denominator A B y) /
      denominator A B y := by rw [sub_div, div_self hd, F]
  have h₂ : F A B y + 1 = (numerator A B y + denominator A B y) /
      denominator A B y := by rw [add_div, div_self hd, F]
  rw [cayley, h₁, h₂, div_div_div_cancel_right₀ hd,
    div_eq_div_iff (sum_pos hA hB hy).ne' (readoutDen_pos hA hB hy).ne']
  have hp : 0 < y + 1 := by linarith
  unfold numerator denominator readoutDen cayley
  field_simp
  ring

theorem ratio_cayley {a b : ℝ} (hb : 0 < b) :
    cayley (a / b) = (a - b) / (a + b) := by
  have h₁ : a / b - 1 = (a - b) / b := by rw [sub_div, div_self hb.ne']
  have h₂ : a / b + 1 = (a + b) / b := by rw [add_div, div_self hb.ne']
  rw [cayley, h₁, h₂, div_div_div_cancel_right₀ hb.ne']

/-- When y = a/b, z = X/R = (a−b)/(a+b). Positive a and b ensure the
input is admissible. The separate denominator condition excludes genuine
poles of the original rational map. -/
theorem pair_readout {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : 1 < A) (hB : B < A + 1) (hd : denominator A B (a/b) ≠ 0) :
    let z := (a - b) / (a + b)
    (F A B (a/b) - 1) / (F A B (a/b) + 1) =
      2 * (A - 1) * z / ((A + 1 - B) + (A + 1 + B) * z^2) := by
  have he := cayley_transform hA hB (div_pos ha hb).le hd
  rw [ratio_cayley hb] at he
  exact he

/-- A labelled ratio reading splits all three states at height 33. -/
theorem three_readings :
    F 9 9 (9/121) = 5569/122049 ∧ F 9 9 (33/33) = 1 ∧
    F 9 9 (121/9) = 122049/5569 := by
  norm_num [F, numerator, denominator]

/-- A finite gain above one with the exact interior fixed points ±1/2. -/
theorem log_three_control :
    1 < Real.log 3 ∧ Real.tanh (Real.log 3 * (1/2)) = 1/2 ∧
    Real.tanh (Real.log 3 * (-1/2)) = -1/2 := by
  have hp := Real.exp_pos (Real.log 3 * (1/2))
  have hs : Real.exp (Real.log 3 * (1/2)) ^ 2 = 3 := by
    rw [pow_two, ← Real.exp_add, show Real.log 3 * (1/2) + Real.log 3 * (1/2) =
      Real.log 3 by ring, Real.exp_log (by norm_num)]
  have he : Real.tanh (Real.log 3 * (1/2)) = 1/2 := by
    rw [Real.tanh_eq, Real.exp_neg, div_eq_iff (add_pos hp (inv_pos.mpr hp)).ne']
    field_simp
    rw [mul_one_div] at hs
    linarith
  refine ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three, he, ?_⟩
  rw [neg_div, mul_neg, Real.tanh_neg, he]

theorem integer_derivative (hd : denominator 9 9 (x^2) ≠ 0) :
    HasDerivAt (fun t : ℝ => F 9 9 (t^2))
      (16*x*(-9*(x^2)^2 + 20*x^2 - 9) / (denominator 9 9 (x^2))^2) x := by
  have hy := hasDerivAt_pow 2 x
  have hn := (((hy.pow 2).const_mul (9:ℝ)).sub (hy.const_mul (9:ℝ))).add_const (1:ℝ)
  have he := ((hy.pow 2).sub (hy.const_mul (9:ℝ))).add_const (9:ℝ)
  unfold F numerator denominator
  convert hn.div he hd using 1
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

/-- Smaller positive stationary abscissa for the printed integer case. -/
def x₀ := Real.sqrt ((10 - Real.sqrt 19) / 9)

theorem turning_data :
    0 < x₀ ∧ x₀ < 1 ∧ -9*(x₀^2)^2 + 20*x₀^2 - 9 = 0 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 19)
  have hl : 4 < Real.sqrt 19 := by nlinarith [Real.sqrt_nonneg 19]
  have hu : Real.sqrt 19 < 5 := by nlinarith
  have h : 0 < (10 - Real.sqrt 19) / 9 := by linarith
  have hx : 0 < x₀ := Real.sqrt_pos.mpr h
  have he : x₀^2 = (10 - Real.sqrt 19) / 9 := Real.sq_sqrt h.le
  refine ⟨hx, by nlinarith, ?_⟩
  rw [he]
  nlinarith only [hs]

theorem integer_den_pos (hx : x^2 < 1) : 0 < denominator 9 9 (x^2) := by
  unfold denominator
  nlinarith [sq_nonneg (x^2)]

theorem stationary :
    HasDerivAt (fun t : ℝ => F 9 9 (t^2)) 0 x₀ ∧
    F 9 9 (x₀^2) ≠ 1 ∧ F 9 9 (x₀^2) ≠ -1 := by
  obtain ⟨hp, hu, hq⟩ := turning_data
  have hd := (integer_den_pos (x := x₀) (by nlinarith)).ne'
  refine ⟨?_, ?_, no_negative_level (by norm_num) (by norm_num) (sq_nonneg x₀) hd⟩
  · simpa only [hq, mul_zero, zero_div] using integer_derivative hd
  · intro h
    rcases (positive_level_iff (by norm_num) hd).mp h with e | e <;> linarith

/-- Strict minimality on the entire open interval (0,1) by a squared
difference identity. This concerns the function, not a pixel coordinate. -/
theorem strict_minimum (hx : 0 < x) (hu : x < 1) (hne : x ≠ x₀) :
    F 9 9 (x₀^2) < F 9 9 (x^2) := by
  obtain ⟨hp, hv, hq⟩ := turning_data
  have hd := integer_den_pos (x := x₀) (by nlinarith)
  have he := integer_den_pos (x := x) (by nlinarith)
  have hdiff : x^2 - x₀^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (add_pos hx hp).ne' (sub_ne_zero.mpr hne)
  rw [F, F, div_lt_div_iff₀ hd he, ← sub_pos]
  have hid : numerator 9 9 (x^2) * denominator 9 9 (x₀^2) -
      numerator 9 9 (x₀^2) * denominator 9 9 (x^2) =
      8 * (10 - 9*x₀^2) * (x^2 - x₀^2)^2 := by
    unfold numerator denominator
    have eq := congrArg (fun v : ℝ => 8 * (x^2-x₀^2) * v) hq
    linarith only [eq]
  rw [hid]
  exact mul_pos (by nlinarith) (sq_pos_of_ne_zero hdiff)

end TriOctagon.SRGThreeWay
