module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Fixed and transported observers on a finite translation group

The update law is assumed equivariant. Its Fourier multiplier, scalar
normalization and feature map must comply with that assumption separately.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGMovingObserver

def Root (a : ℝ) (z : ℂ) : Prop := z^2 + 2 * (a:ℂ) * z + 1 = 0

theorem reciprocal {a : ℝ} {z : ℂ} (h : Root a z) : Root a z⁻¹ := by
  unfold Root at *
  have nz : z ≠ 0 := by intro e; simp [e] at h
  field_simp
  linear_combination h

theorem cartesian {a : ℝ} {z : ℂ} (h : Root a z) :
    z.re^2 - z.im^2 + 2*a*z.re + 1 = 0 ∧ z.im*(z.re+a) = 0 := by
  unfold Root at h
  rw [Complex.ext_iff] at h
  simp [pow_two, Complex.mul_re, Complex.mul_im] at h
  constructor
  · nlinarith [h.1]
  · nlinarith [h.2]

theorem on_circle_iff {a : ℝ} {z : ℂ} (h : Root a z) : ‖z‖ = 1 ↔ |a| ≤ 1 := by
  obtain ⟨hr, hi⟩ := cartesian h
  have sq : ‖z‖^2 = z.re^2 + z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hh : |a|^2 = a^2 := sq_abs a
  rcases mul_eq_zero.mp hi with im | re
  · rw [im] at hr sq
    have nz : z.re ≠ 0 := by intro e; norm_num [e] at hr
    constructor
    · intro hz
      have m : z.re*(z.re+a) = 0 := by nlinarith
      have e := (mul_eq_zero.mp m).resolve_left nz
      rw [show a = -z.re by linarith, abs_neg]
      nlinarith [sq_abs z.re]
    · intro ha
      have b : a^2 ≤ 1 := by nlinarith [abs_nonneg a]
      have e : z.re + a = 0 := by nlinarith [sq_nonneg (z.re+a)]
      rw [show a = -z.re by linarith] at hr
      nlinarith [norm_nonneg z]
  · rw [show a = -z.re by linarith] at hr ⊢
    rw [abs_neg]
    constructor
    · intro _
      nlinarith [sq_nonneg z.im, sq_abs z.re]
    · intro _
      nlinarith [norm_nonneg z]

theorem test_pair {z w : ℂ} (h : Root (3/2) z) (k : Root (3/4) w) :
    ‖z‖ ≠ 1 ∧ ‖w‖ = 1 := by
  rw [Ne, on_circle_iff h, on_circle_iff k]
  norm_num

theorem dilated (a : ℝ) (z : ℂ) (nz : z ≠ 0) :
    z * (1 + 2*(a:ℂ)*z⁻¹ + (z⁻¹)^2) = z + 2*(a:ℂ) + z⁻¹ := by
  field_simp

variable {G : Type*} [AddCommGroup G]

def move {α : Type*} (d : G) (f : G → α) (x : G) : α := f (x+d)

theorem observer {α : Type*} (d : G) (f : G → α) (x : G) :
    move d f (x-d) = f x := by simp [move]

theorem pointwise {α β : Type*} (d : G) (f : G → α) (g : α → β) :
    g ∘ move d f = move d (g ∘ f) := rfl

variable [Fintype G]

def coeff (χ f : G → ℂ) := ∑ x, χ x * f x

theorem phase {χ : G → ℂ} (d : G) (f : G → ℂ) (law : ∀ x, χ (x+d) = χ x * χ d) :
    coeff χ f = χ d * coeff χ (move d f) := by
  unfold coeff
  rw [← Equiv.sum_comp (Equiv.addRight d) (fun x => χ x * f x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change χ (x+d)*f (x+d) = χ d*(χ x * f (x+d))
  rw [law]
  ring

theorem equal_power {χ : G → ℂ} (d : G) (f : G → ℂ)
    (law : ∀ x, χ (x+d) = χ x * χ d) (unit : ‖χ d‖ = 1) :
    ‖coeff χ f‖^2 = ‖coeff χ (move d f)‖^2 := by
  rw [phase d f law, norm_mul, unit, one_mul]

omit [Fintype G] in
theorem equivariant_history (d : G) (f : G → ℂ) (T : (G → ℂ) → (G → ℂ))
    (comm : ∀ g, T (move d g) = move d (T g)) (n : ℕ) :
    T^[n] (move d f) = move d (T^[n] f) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, comm, Function.iterate_succ_apply']

theorem whole_history {χ : G → ℂ} (d : G) (f : G → ℂ) (T : (G → ℂ) → (G → ℂ))
    (comm : ∀ g, T (move d g) = move d (T g))
    (law : ∀ x, χ (x+d) = χ x * χ d) (unit : ‖χ d‖ = 1) (n : ℕ) :
    ‖coeff χ (T^[n] f)‖^2 = ‖coeff χ (T^[n] (move d f))‖^2 ∧
      T^[n] (move d f) = move d (T^[n] f) := by
  rw [equivariant_history d f T comm n]
  exact ⟨equal_power d _ law unit, rfl⟩

def column (x : ZMod 24) : ℝ :=
  if x.val % 6 = 0 then 3/2 else if x.val % 6 = 1 ∨ x.val % 6 = 5 then 3/4
  else if x.val % 6 = 3 then -(3/2) else -(3/4)

theorem one_cell : column 0 = 3/2 ∧ move 1 column 0 = 3/4 ∧ move 1 column (-1) = 3/2 := by
  norm_num [move,column, show (1 : ZMod 24).val = 1 by decide]

end TriOctagon.SRGMovingObserver
