module

public import TriOctagon.DigitInputs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

/-! SRG Origins §3.1, equations (2)–(4). Keep circle radius, triangle
side and triangle circumradius distinct. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real


theorem projections :
    cos (π/4) = Real.sqrt 2 / 2 ∧ sin (3*π/4) = Real.sqrt 2 / 2 ∧
    cos (π/4) * sin (3*π/4) = 1/2 := by
  rw [show 3*π/4 = π-π/4 by ring,Real.sin_pi_sub,cos_pi_div_four,sin_pi_div_four]
  exact ⟨rfl,rfl,by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]⟩

def Both (a d x y : ℝ) : Prop := x^2+y^2 = a^2 ∧ (x-d)^2+y^2 = a^2

variable {a d x y : ℝ}

theorem midpoint (hd : 0 < d) :
    Both a d x y ↔ x = d/2 ∧ y^2 = a^2 - d^2/4 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hx : x = d/2 := by
      apply mul_left_cancel₀ hd.ne'
      linear_combination h₁/2 - h₂/2
    subst x
    exact ⟨rfl,by linarith⟩
  · rintro ⟨rfl,hy⟩
    constructor <;> linarith

theorem intersections (hd : 0 < d) (hd' : d ≤ 2*a) :
    Both a d x y ↔ x = d/2 ∧ (y = √(a^2-d^2/4) ∨ y = -√(a^2-d^2/4)) := by
  have h : 0 ≤ a^2-d^2/4 := by nlinarith
  rw [midpoint hd,← sq_eq_sq_iff_eq_or_eq_neg,Real.sq_sqrt h]

theorem vesica (ha : 0 < a) :
    Both a a x y ↔ x = a * cos (π/3) ∧ y^2 = (a * sin (π/3))^2 := by
  rw [midpoint ha,Real.cos_pi_div_three,mul_pow,Real.sin_pi_div_three,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring_nf

theorem diagonal (ha : 0 < a) :
    Both a (√2*a) x y ↔ x = a * cos (π/4) ∧ y^2 = (a * sin (π/4))^2 := by
  rw [midpoint (by positivity),Real.cos_pi_div_four,Real.sin_pi_div_four,mul_pow,mul_pow,
    div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

theorem separate (ha : 0 < a) (h : Both a a x y) : ¬ Both a (√2*a) x y := by
  intro hc
  have hv := ((midpoint ha).mp h).2
  have hq := ((midpoint (by positivity)).mp hc).2
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hq
  nlinarith

theorem inradius (ha : 0 < a) {r : ℝ} (h : Both a a x y)
    (area : a*y/2 = 3*a*r/2) :
    r = y/3 ∧ (r/a)^2 = 1/12 ∧ (r/(a/√3))^2 = 1/4 := by
  have hy : y = 3*r := by
    apply mul_left_cancel₀ ha.ne'
    linarith
  have hh := ((midpoint ha).mp h).2
  rw [hy] at hh
  rw [hy,div_pow,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨by ring,?_,?_⟩ <;> field_simp <;> linarith

theorem scale_invariant {c r : ℝ} (hc : 0 < c) :
    ((c*r)/(c*a))^2 = (r/a)^2 := by rw [mul_div_mul_left _ _ hc.ne']

theorem gamma_gap :
    0.003660 < Digits.gamma - 1/12 ∧ Digits.gamma - 1/12 < 0.003662 := by
  constructor <;> linarith [Digits.gamma_bounds.1,Digits.gamma_bounds.2]

end TriOctagon.OriginsProbe
