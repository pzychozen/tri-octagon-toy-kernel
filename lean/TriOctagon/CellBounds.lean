module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Tactic.FieldSimp

/-!
# Strict 12-bit rounding cells at one-eighth period

The half-angle identity reduces the pulse factor to three square roots
and π. Open half-cells make the results independent of any tie convention.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CellBounds
open scoped Real

def delta : ℝ := 2*2 / 2^12
def B1 : ℝ := (Real.sin (π/32)/(π/32))^2
def c0 := B1/4 * Real.sqrt (3/7)
def s0 := B1/4 * Real.sqrt (4/7)
def e := (s0-c0)/Real.sqrt 2
def f := (s0+c0)/Real.sqrt 2

private theorem root_bounds {a x b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : a^2 < x) (hu : x < b^2) : a < Real.sqrt x ∧ Real.sqrt x < b := by
  have hx := Real.sq_sqrt ((sq_nonneg a).trans hl.le)
  have hr := Real.sqrt_nonneg x
  constructor <;> nlinarith

private theorem root_two :
    1.41421356237309 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421356237310 := by
  apply root_bounds <;> norm_num

private theorem root_four :
    1.84775906502257 < Real.sqrt (2 + Real.sqrt 2) ∧
    Real.sqrt (2 + Real.sqrt 2) < 1.84775906502258 := by
  apply root_bounds <;> linarith only [root_two.1,root_two.2]

private theorem root_eight :
    1.96157056080645 < Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 2)) ∧
    Real.sqrt (2 + Real.sqrt (2 + Real.sqrt 2)) < 1.96157056080647 := by
  apply root_bounds <;> linarith only [root_four.1,root_four.2]

theorem pulse : 0.996791364044 < B1 ∧ B1 < 0.996791364046 := by
  have hl := pow_lt_pow_left₀ Real.pi_gt_d20 (by norm_num) (show (2:ℕ) ≠ 0 by decide)
  have hu := pow_lt_pow_left₀ Real.pi_lt_d20 Real.pi_pos.le (show (2:ℕ) ≠ 0 by decide)
  rw [B1,div_pow,Real.sin_sq_eq_half_sub,show 2*(π/32) = π/16 by ring,Real.cos_pi_div_sixteen,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [hl,hu,root_eight.1,root_eight.2]

theorem cosine_component :
    167.053600102 < c0/delta ∧ c0/delta < 167.053600104 := by
  have h : 0.654653670707 < Real.sqrt (3/7) ∧ Real.sqrt (3/7) < 0.654653670708 := by
    apply root_bounds <;> norm_num
  have hp : 0 < B1 := by linarith only [pulse.1]
  have hl := mul_lt_mul_of_pos_right pulse.1 (show 0 < (0.654653670707:ℝ) by norm_num)
  have hu := mul_lt_mul_of_pos_right pulse.2 (show 0 < (0.654653670708:ℝ) by norm_num)
  unfold c0 delta
  constructor <;> linarith only [hl,hu,mul_lt_mul_of_pos_left h.1 hp,mul_lt_mul_of_pos_left h.2 hp]

theorem sine_component :
    192.896881976 < s0/delta ∧ s0/delta < 192.896881978 := by
  have h : 0.755928946018 < Real.sqrt (4/7) ∧ Real.sqrt (4/7) < 0.755928946019 := by
    apply root_bounds <;> norm_num
  have hp : 0 < B1 := by linarith only [pulse.1]
  have hl := mul_lt_mul_of_pos_right pulse.1 (show 0 < (0.755928946018:ℝ) by norm_num)
  have hu := mul_lt_mul_of_pos_right pulse.2 (show 0 < (0.755928946019:ℝ) by norm_num)
  unfold s0 delta
  constructor <;> linarith only [hl,hu,mul_lt_mul_of_pos_left h.1 hp,mul_lt_mul_of_pos_left h.2 hp]

theorem difference_component :
    18.273959 < e/delta ∧ e/delta < 18.273960 := by
  rw [show e/delta = (s0/delta - c0/delta)/Real.sqrt 2 by unfold e; ring,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [cosine_component.1,cosine_component.2,sine_component.1,
    sine_component.2,root_two.1,root_two.2]

theorem sum_component :
    254.523426 < f/delta ∧ f/delta < 254.523427 := by
  rw [show f/delta = (s0/delta + c0/delta)/Real.sqrt 2 by unfold f; ring,
    lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [cosine_component.1,cosine_component.2,sine_component.1,
    sine_component.2,root_two.1,root_two.2]

def cell (v : ℝ) (m : ℤ) := (m:ℝ)-1/2 < v/delta ∧ v/delta < (m:ℝ)+1/2

theorem strict_cells : cell c0 167 ∧ cell s0 193 ∧ cell e 18 ∧ cell f 255 := by
  refine ⟨?_,?_,?_,?_⟩ <;> unfold cell <;> constructor <;> push_cast <;>
    linarith only [cosine_component.1,cosine_component.2,sine_component.1,sine_component.2,
      difference_component.1,difference_component.2,sum_component.1,sum_component.2]

theorem neg_cell {v : ℝ} {m : ℤ} (h : cell v m) : cell (-v) (-m) := by
  unfold cell at *
  rw [Int.cast_neg,neg_div]
  constructor <;> linarith

theorem translate {v : ℝ} {m : ℤ} (h : cell v m) (k : ℤ) :
    ((k+m : ℤ):ℝ)-1/2 < k + v/delta ∧ k + v/delta < ((k+m : ℤ):ℝ)+1/2 := by
  rw [Int.cast_add]
  unfold cell at h
  constructor <;> linarith

theorem translated_code {v : ℝ} {m : ℤ} (h : cell v m) (k : ℤ) :
    round ((k:ℝ) + v/delta) = k+m :=
  round_eq_iff.mpr ⟨(translate h k).1.le,(translate h k).2⟩

theorem code {v : ℝ} {m : ℤ} (h : cell v m) : round (v/delta) = m :=
  round_eq_iff.mpr ⟨h.1.le,h.2⟩

theorem codes : round (c0/delta) = 167 ∧ round (s0/delta) = 193 ∧
    round (e/delta) = 18 ∧ round (f/delta) = 255 :=
  ⟨code strict_cells.1,code strict_cells.2.1,code strict_cells.2.2.1,code strict_cells.2.2.2⟩

end TriOctagon.CellBounds
