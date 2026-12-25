module

public import TriOctagon.Crystal
public import TriOctagon.Transport

/-!
# Three-panel readout for the isolated late-return experiment

The folded normals fix three weights. Feeding a pair of independent face sums
to one coherent detector is an extra experimental rule. No receiver updates
or claims about transmission accuracy follow from these identities.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Interference

open scoped ComplexConjugate
open Crystal (Panel sqrt_three_sq)

/-- The lab's three panels in their stored order. -/
def index : Panel → Shell.Panel
  | .A => 0
  | .B => 1
  | .C => 2

def axis (p : Panel) : ℂ :=
  ⟨(Shell.normal (index p)).1, (Shell.normal (index p)).2.1⟩

theorem axis_agreement (p : Panel) :
    ((axis p).re, (axis p).im) = Crystal.normal p := by
  cases p <;> rfl

def weight (p : Panel) := axis p * conj (axis .A)
def omega : ℂ := ⟨-1/2, Real.sqrt 3/2⟩

/-- Reference, positive 120 degrees, negative 120 degrees. -/
def row : Panel → ℂ
  | .A => 1
  | .B => omega
  | .C => conj omega

theorem panel_weights (p : Panel) : weight p = row p := by
  cases p <;> apply Complex.ext <;>
    norm_num [weight, row, omega, axis, Shell.normal, index] <;>
    ring_nf <;> rw [sqrt_three_sq] <;> ring

theorem weight_unit (p : Panel) : Complex.normSq (weight p) = 1 := by
  rw [panel_weights]
  cases p <;> norm_num [row, omega, Complex.normSq_apply] <;>
    linear_combination (1/4) * sqrt_three_sq

/-- Opposite frame changes leave the relative factor exp(-2 i theta).
At the three sampled directions this is the original weight. -/
theorem outward_frames (p : Panel) : (conj (weight p))^2 = weight p := by
  rw [panel_weights]
  cases p <;> apply Complex.ext <;> norm_num [row, omega, pow_two] <;>
    ring_nf <;> rw [sqrt_three_sq] <;> ring

theorem parallel_frames (p : Panel) : weight p * conj (weight p) = weight .A := by
  rw [Complex.mul_conj, weight_unit, panel_weights, row, Complex.ofReal_one]

/-- Face sums are normalized before taking these measurements. -/
def balanced (u v w : ℂ) : ℂ := (u+v+w) / (Real.sqrt 3 : ℂ)

def power (a b : ℂ) (p : Panel) := Complex.normSq (a + weight p * b) / 3
def energy (a b : ℂ) := Complex.normSq a + Complex.normSq b
def cross (a b : ℂ) := a * conj b

/-- The raw optical amplitude carries a second normalization by √3. -/
theorem power_normalization (a b : ℂ) (p : Panel) :
    Complex.normSq ((a + weight p * b) / (Real.sqrt 3 : ℂ)) = power a b p := by
  have h : Complex.normSq (Real.sqrt 3 : ℂ) = 3 := by
    simp [Complex.normSq_apply]
  rw [map_div₀, h, power]

theorem measurement (a b : ℂ) (p : Panel) :
    power a b p = (energy a b + 2*(conj (weight p) * cross a b).re)/3 := by
  rw [power, Complex.normSq_add, Complex.normSq_mul, weight_unit, one_mul, map_mul]
  unfold energy cross
  rw [show a * (conj (weight p) * conj b) = conj (weight p) * (a * conj b) by ring]

def total (v : Panel → ℝ) := v .A + v .B + v .C

def reconstruct (v : Panel → ℝ) : ℂ :=
  weight .A * v .A + weight .B * v .B + weight .C * v .C

theorem total_power (a b : ℂ) : total (power a b) = energy a b := by
  simp [total, measurement, panel_weights, row, omega, Complex.mul_re]
  ring

theorem quadrature (a b : ℂ) :
    Real.sqrt 3 / 2 * (power a b .B - power a b .C) = (cross a b).im := by
  simp [measurement, panel_weights, row, omega, Complex.mul_re]
  linear_combination ((cross a b).im/3) * sqrt_three_sq

theorem inversion (a b : ℂ) : reconstruct (power a b) = a * conj b := by
  change _ = cross a b
  apply Complex.ext
  · simp [reconstruct, measurement, panel_weights, row, omega, Complex.mul_re]
    ring
  · simp [reconstruct, panel_weights, row, omega, Complex.mul_im]
    linear_combination quadrature a b

theorem inversion_nonzero (a b : ℂ) :
    reconstruct (power a b) ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0 := by
  rw [inversion]
  simp

/-- Complete identifiability statement for the three powers. -/
theorem same_reading (a b c d : ℂ) :
    power a b = power c d ↔ energy a b = energy c d ∧ cross a b = cross c d := by
  constructor
  · intro h
    constructor
    · rw [← total_power, h, total_power]
    · unfold cross
      rw [← inversion, h, inversion]
  · rintro ⟨he, hx⟩
    funext p
    rw [measurement, measurement, he, hx]

theorem common_rotation (a b q : ℂ) (hq : Complex.normSq q = 1) :
    power (q*a) (q*b) = power a b := by
  apply (same_reading ..).mpr
  constructor
  · simp [energy, Complex.normSq_mul, hq]
  · unfold cross
    rw [map_mul, show q*a*(conj q * conj b) = q*conj q * (a*conj b) by ring,
        Complex.mul_conj, hq, Complex.ofReal_one, one_mul]

theorem independent_rotations_total (a b q r : ℂ)
    (hq : Complex.normSq q = 1) (hr : Complex.normSq r = 1) :
    total (power (q*a) (r*b)) = total (power a b) := by
  simp [total_power, energy, Complex.normSq_mul, hq, hr]

theorem exchange (a b : ℂ) : power b a .B = power a b .C := by
  simp [measurement, panel_weights, row, omega, energy, cross, Complex.mul_re, Complex.mul_im]
  ring

/-- A single panel cannot recover arbitrary complex cross terms. -/
theorem single_panel_ambiguity (p : Panel) :
    ∃ a b c d : ℂ, power a b p = power c d p ∧ cross a b ≠ cross c d := by
  refine ⟨weight p, Complex.I, weight p, -Complex.I, ?_, ?_⟩
  · unfold power
    simp only [← mul_one_add, Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  · have hn : weight p ≠ 0 := Complex.normSq_pos.mp (by rw [weight_unit]; norm_num)
    unfold cross
    rw [ne_eq, mul_right_inj' hn]
    intro h
    have := congrArg Complex.im h
    norm_num at this

/-- The new scalar broadcast applied to a single nonnegative power. -/
def broadcast (x : ℝ) := Real.sqrt x / (1 + Real.sqrt x)

theorem broadcast_range (x : ℝ) : 0 ≤ broadcast x ∧ broadcast x < 1 := by
  have hx := Real.sqrt_nonneg x
  have h : 0 < 1 + Real.sqrt x := by linarith
  unfold broadcast
  exact ⟨div_nonneg hx h.le, (div_lt_iff₀ h).mpr (by linarith)⟩

theorem broadcast_injective {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    broadcast x = broadcast y ↔ x = y := by
  constructor
  · intro h
    unfold broadcast at h
    rw [div_eq_div_iff (by linarith [Real.sqrt_nonneg x] : 1 + Real.sqrt x ≠ 0)
        (by linarith [Real.sqrt_nonneg y] : 1 + Real.sqrt y ≠ 0)] at h
    have e : Real.sqrt x = Real.sqrt y := by linarith
    rw [← Real.sq_sqrt hx, e, Real.sq_sqrt hy]
  · rintro rfl
    rfl

theorem scalar_reading (a b c d : ℂ) (p : Panel) :
    broadcast (power a b p) = broadcast (power c d p) ↔ power a b p = power c d p :=
  broadcast_injective (div_nonneg (Complex.normSq_nonneg _) (by norm_num))
    (div_nonneg (Complex.normSq_nonneg _) (by norm_num))

end TriOctagon.Interference
