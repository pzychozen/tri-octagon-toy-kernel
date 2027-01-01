module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Two reflections and a conditional quotient theorem

The lattice Mellin identity and continuation are analytic inputs.
The quotient is the regular extension, never division at a common zero.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.SRGMirror
open Polynomial Asymptotics Bornology Filter

def factor (z : ℂ) : ℂ := (z-1)*(z-3)*(z-5)*(z-7)*(z-9)*(z-11)

theorem factor_reflection (z : ℂ) : factor (12-z) = factor z := by
  unfold factor
  ring

theorem doubled (s : ℂ) : 12-(s+11) = 1-s ∧ 12-(-10-s) = 22+s := by
  constructor <;> ring

theorem normalized (s : ℂ) : 12-(s+11/2) = (1-s)+11/2 := by ring

theorem weight_independent (k x : ℝ) : k-(x+(k-1)) = 1-x := by ring

theorem fixed_iff (k x : ℝ) : k-(x+(k-1)) = x ↔ x = 1/2 := by
  rw [weight_independent]
  constructor <;> intro h <;> linarith

/-- For nonnegative zero orders, a second reflection removes the extra factor. -/
theorem isolate_orders {s r right stray extra far far' : ℕ}
    (one : right + s = r + stray) (two : stray + extra = far + far')
    (a : right = 0) (b : far = 0) (c : far' = 0) : s = r := by omega

theorem regular_ratio {A B C D : ℂ} (h : A * B = C * D) (ha : A ≠ 0) (hb : B ≠ 0) :
    C / A * (D / B) = 1 := by
  rw [div_mul_div_comm, ← h, div_self (mul_ne_zero ha hb)]

def Reciprocal (Q : ℂ → ℂ) : Prop := ∀ z, Q z * Q (z+11) = 1

variable {Q : ℂ → ℂ}

theorem nonvanishing (hr : Reciprocal Q) (z : ℂ) : Q z ≠ 0 :=
  left_ne_zero_of_mul (show Q z * Q (z + 11) ≠ 0 by rw [hr z]; exact one_ne_zero)

theorem period (hr : Reciprocal Q) : Function.Periodic Q 22 := by
  intro z
  apply mul_left_cancel₀ (nonvanishing hr (z+11))
  rw [mul_comm _ (Q z), hr z, show z + 22 = z + 11 + 11 by ring, hr (z+11)]

theorem translate (hr : Reciprocal Q) (z : ℂ) :
    ∃ w : ℂ, 2 ≤ w.re ∧ w.re ≤ 24 ∧ w.im = z.im ∧ Q w = Q z := by
  let n := ⌊(z.re-2)/22⌋
  refine ⟨z + (-n) • (22 : ℂ), ?_, ?_, ?_, (period hr).zsmul (-n) z⟩
  · have h : (n : ℝ) ≤ (z.re-2)/22 := Int.floor_le _
    simp [zsmul_eq_mul]
    linarith
  · have h : (z.re-2)/22 < (n : ℝ)+1 := Int.lt_floor_add_one _
    simp [zsmul_eq_mul]
    linarith
  · simp [zsmul_eq_mul]

/-- A bound on a single strip suffices, including the low imaginary heights. -/
def Strip (Q : ℂ → ℂ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ w : ℂ, 2 ≤ w.re → w.re ≤ 24 → ‖Q w‖ ≤ c * (max 1 |w.im|)^n

theorem global_growth {c : ℝ} {n : ℕ} (hr : Reciprocal Q) (hc : 0 ≤ c)
    (hs : Strip Q c n) : Q =O[cobounded ℂ] (fun z : ℂ => z^n) := by
  refine isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz
  obtain ⟨w, lo, hi, him, hq⟩ := translate hr z
  have h := hs w lo hi
  rw [hq, him] at h
  rw [norm_pow]
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_of_le_right (abs_nonneg z.im))
      (max_le hz (Complex.abs_im_le_norm z)) n) hc)

/-- Conditional mirror rigidity. The analytic premises are explicit. -/
theorem rigidity {c : ℝ} {n : ℕ} (hr : Reciprocal Q) (hc : 0 ≤ c)
    (hs : Strip Q c n) (he : Differentiable ℂ Q) (anchor : Q 1 = 1) (z : ℂ) :
    Q z = 1 := by
  obtain ⟨p, _, eq⟩ := he.exists_eq_polynomial_eval_of_isBigO_pow (global_growth hr hc hs)
  have hd : p.degree = 0 := by
    by_contra h
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_root p h
    apply nonvanishing hr w
    rw [eq]
    exact hw
  rw [eq, eq_C_of_degree_le_zero hd.le] at anchor ⊢
  simp only [eval_C] at anchor ⊢
  exact anchor


/-- A symmetric box with a unique zero forces that zero onto the line. -/
theorem lone_zero {z : ℂ} {box : Set ℂ} {zero : ℂ → Prop}
    (inside : z ∈ box) (hz : zero z)
    (reflect : ∀ u ∈ box, zero u →
      1 - (starRingEnd ℂ) u ∈ box ∧ zero (1 - (starRingEnd ℂ) u))
    (unique : ∀ u ∈ box, zero u → u = z) : z.re = 1 / 2 := by
  obtain ⟨i,e⟩ := reflect z inside hz
  have eq := congrArg Complex.re (unique _ i e)
  simp at eq
  linarith

/-- The two strict endpoint margins come from the independent interval calculation.
The test variable is the displacement from weight centre six. -/
theorem mixture {F D : ℝ → ℝ} {c : ℝ} (lo : 9/25 ≤ c) (hi : c ≤ 12/25)
    (cont : Continuous fun t => F t + c * D t)
    (symm : ∀ t, F (-t) + c * D (-t) = F t + c * D t)
    (d₀ : D 0 < 0) (d₁ : D (1/2) < 0)
    (left : 0 < F 0 + 12/25 * D 0)
    (right : F (1/2) + 9/25 * D (1/2) < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1/2 ∧ F t + c * D t = 0 ∧ F (-t) + c * D (-t) = 0 := by
  have hp : 0 < F 0 + c * D 0 := by nlinarith
  have hn : F (1/2) + c * D (1/2) < 0 := by nlinarith
  obtain ⟨t, ⟨a,b⟩, e⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1/2 by norm_num)
    cont.continuousOn (show (0 : ℝ) ∈ Set.Icc (F (1/2) + c * D (1/2)) (F 0 + c * D 0)
      from ⟨hn.le,hp.le⟩)
  change F t + c * D t = 0 at e
  refine ⟨t, a.lt_of_ne ?_, b.lt_of_ne ?_, e, (symm t).trans e⟩
  · intro eq; subst t; exact hp.ne e.symm
  · intro eq; subst t; exact hn.ne e

end TriOctagon.SRGMirror
