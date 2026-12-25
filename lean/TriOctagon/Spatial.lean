module

public import TriOctagon.FourierBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # GM03 all-direction coverage and the neutral locus -/

@[expose] public section
noncomputable section
namespace TriOctagon.Spatial
open FourierBox GravityBox
open scoped Real

private theorem product_diff {a b u v A B D E : ℝ} (ha : |a| ≤ A) (hv : |v| ≤ B)
    (hd : |a-u| ≤ D) (he : |b-v| ≤ E) :
    |a*b-u*v| ≤ A*E+D*B := by
  rw [show a*b-u*v = a*(b-v)+(a-u)*v by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha he (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hv (abs_nonneg _) ((abs_nonneg _).trans hd))

/-- Bound for either component of the simultaneous fixed-point map. -/
theorem contraction {a b i j x y u v D : ℝ} (h : Range a b i j)
    (hx : x ∈ box) (hy : y ∈ box) (_hu : u ∈ box) (hv : v ∈ box)
    (h₁ : |x-u| ≤ D) (h₂ : |y-v| ≤ D) :
    |(1-work (coeff a b i j) x y/2) - (1-work (coeff a b i j) u v/2)| ≤ 73/2880*D := by
  have ha : ∀ {z : ℝ}, z ∈ box → |z| ≤ 3/2 := by
    intro z hz
    rw [abs_le]
    exact ⟨by linarith [hz.1], hz.2⟩
  have hyy := product_diff (ha hy) (ha hv) h₂ h₂
  rw [← sq, ← sq] at hyy
  have hxy := product_diff (ha hx) (ha hv) h₁ h₂
  have hxyy := product_diff (ha hx) (show |v^2| ≤ 9/4 by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hv.1,hv.2]) h₁ hyy
  have hb := limits h
  generalize coeff a b i j = c at *
  have hm {p q A B : ℝ} (hp : |p| ≤ A) (hq : |q| ≤ B) : - (A*B) ≤ p*q ∧ p*q ≤ A*B :=
    abs_le.mp (by rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp))
  unfold work
  rw [abs_le]
  constructor <;> linarith only [hm hb.q h₁, hm hb.r h₂, hm hb.s hyy, hm hb.s hxy,
    hm hb.t hxyy, (abs_nonneg _).trans h₁]

theorem coverage {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/4)) (hb : b ∈ Set.Icc (0:ℝ) 1000000)
    {n : Stores.V} (hn : Stores.dot n n = 1) : Range a b (n 0) (n 1) :=
  ⟨ha,hb,(unit_direction n hn).1,(unit_direction n hn).2⟩

def change (a b i j s : ℝ) := pair a b i j s s - pair a b i j 0 0

theorem scalar (a b i j s : ℝ) :
    4*s*residual (coeff a b i j) s s =
      4*s*(s-1) + change a b i j s := by
  rw [change,pair_formula,pair_formula]
  unfold FourierBox.residual work poly
  ring

theorem sign {a b i j s : ℝ} (h : Range a b i j) (hs : s ∈ box)
    (root : residual (coeff a b i j) s s = 0) :
    (s = 1 ↔ change a b i j 1 = 0) ∧ (s < 1 ↔ 0 < change a b i j 1) ∧
      (1 < s ↔ change a b i j 1 < 0) := by
  have h1 : (1:ℝ) ∈ box := by norm_num [box]
  have f := strict (limits h)
  have he := scalar a b i j 1
  rcases lt_trichotomy s 1 with hl|hl|hl
  · have hh : residual (coeff a b i j) s s < residual (coeff a b i j) 1 1 := f hs h1 hl
    have hp : 0 < change a b i j 1 := by linarith
    simp [hl,hl.ne,hl.not_gt,hp,hp.ne',hp.not_gt]
  · subst s
    have hp : change a b i j 1 = 0 := by linarith
    simp [hp]
  · have hh : residual (coeff a b i j) 1 1 < residual (coeff a b i j) s s := f h1 hs hl
    have hp : change a b i j 1 < 0 := by linarith
    simp [hl,hl.ne',hl.not_gt,hp,hp.ne,hp.not_gt]

def angular (A B r z : ℝ) := A/r + B/r^3*(1-3*z)
def critical (A B : ℝ) := Real.sqrt (2*B/A)
def tilt (A B r : ℝ) := (1+A/B*r^2)/3

theorem endpoint {a b i j r z : ℝ}
    (hz : (i*X 1+j*Y 1)^2 = z*(X 1^2+Y 1^2)) :
    change (a/r) (b/r^3) i j 1 =
      angular (a*(9-mass 1^2)) (b*(X 1^2+Y 1^2)) r z := by
  rw [change,pair,pair,angular]
  have h₀ : mass 0 = 3 := by simp [mass]
  rw [h₀, show X 0 = 0 by simp [X], show Y 0 = 0 by simp [Y]]
  linear_combination -3*(b/r^3)*hz

private theorem mul_neg_iff_of_pos_left {x y : ℝ} (hx : 0 < x) :
    x*y < 0 ↔ y < 0 := by simpa using (show x*y < x*0 ↔ y < 0 from mul_lt_mul_iff_right₀ hx)

theorem locus {A B r z : ℝ} (hB : 0 < B) (hr : 0 < r) :
    (angular A B r z = 0 ↔ z = tilt A B r) ∧
    (0 < angular A B r z ↔ z < tilt A B r) ∧
    (angular A B r z < 0 ↔ tilt A B r < z) := by
  have h : angular A B r z = 3*B/r^3*(tilt A B r-z) := by
    unfold angular tilt
    field_simp
    ring
  have hp : 0 < 3*B/r^3 := by positivity
  rw [h, mul_eq_zero, or_iff_right hp.ne', sub_eq_zero, eq_comm,
    mul_pos_iff_of_pos_left hp, mul_neg_iff_of_pos_left hp, sub_pos, sub_neg]
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem threshold {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) :
    0 < tilt A B r ∧
    (tilt A B r < 1 ↔ r < critical A B) ∧ (tilt A B r = 1 ↔ r = critical A B) ∧
    (1 < tilt A B r ↔ critical A B < r) := by
  have hc : 0 < critical A B := by unfold critical; positivity
  have hs : critical A B ^ 2 = 2*B/A := Real.sq_sqrt (by positivity)
  have ht : tilt A B r - 1 = A/(3*B)*(r^2-critical A B^2) := by
    rw [hs, tilt]
    field_simp
    ring
  rw [sq_sub_sq] at ht
  have hq : 0 < A/(3*B)*(r+critical A B) := by positivity
  rw [← mul_assoc] at ht
  refine ⟨by unfold tilt; positivity, ?_, ?_, ?_⟩
  · rw [← sub_neg, ht, mul_neg_iff_of_pos_left hq, sub_neg]
  · rw [← sub_eq_zero, ht, mul_eq_zero, or_iff_right hq.ne', sub_eq_zero]
  · rw [← sub_pos, ht, mul_pos_iff_of_pos_left hq, sub_pos]

theorem interior_angle {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hc : r < critical A B) : ∃! θ : ℝ, θ ∈ Set.Ioo 0 (π/2) ∧ angular A B r (Real.cos θ ^ 2) = 0 := by
  have h := threshold hA hB hr
  have hp := h.1
  have hu := h.2.1.mpr hc
  have hv : 0 < Real.sqrt (tilt A B r) := Real.sqrt_pos.mpr hp
  have hw : Real.sqrt (tilt A B r) < 1 := by
    nlinarith [Real.sq_sqrt hp.le]
  refine ⟨Real.arccos (Real.sqrt (tilt A B r)), ⟨⟨Real.arccos_pos.mpr hw,
    Real.arccos_lt_pi_div_two.mpr hv⟩, ?_⟩, ?_⟩
  · rw [(locus hB hr).1, Real.cos_arccos (by linarith) hw.le, Real.sq_sqrt hp.le]
  · rintro θ ⟨⟨hl, hh⟩, hθ⟩
    rw [(locus hB hr).1] at hθ
    have ht : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh⟩
    rw [← hθ, Real.sqrt_sq ht.le, Real.arccos_cos hl.le (by linarith)]

end TriOctagon.Spatial
