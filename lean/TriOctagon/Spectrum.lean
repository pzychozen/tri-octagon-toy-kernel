module

public import TriOctagon.Cover
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-! Exact Fourier modes and periodic sectors for the signed two-incidence ring. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Spectrum
open Native
open scoped Real
variable {n : ℕ} [NeZero n]

def mode (j : ZMod n) : State n := fun i => ZMod.stdAddChar (j*i)
def angle (j : ZMod n) : ℝ := 2*π*j.val/n
def eigen (j : ZMod n) : ℝ := 2*Real.cos (angle j) - 2

theorem mode_origin (j : ZMod n) : mode j 0 = 1 := by
  simp [mode]

theorem mode_shift (j i d : ZMod n) : mode j (i+d) = mode j i * mode j d := by
  rw [mode, mul_add, AddChar.map_add_eq_mul]
  rfl

theorem mode_phase (j : ZMod n) :
    ZMod.stdAddChar j = Complex.exp ((angle j : ℂ)*Complex.I) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold angle
  push_cast
  congr 1
  ring

theorem character_pair (j : ZMod n) :
    ZMod.stdAddChar (-j) + ZMod.stdAddChar j = 2 * (Real.cos (angle j) : ℂ) := by
  rw [AddChar.map_neg_eq_inv, mode_phase, ← Complex.exp_neg, ← neg_mul,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

omit [NeZero n] in
theorem sine_dispersion (j : ZMod n) :
    eigen j = -4 * Real.sin (π*j.val/n)^2 := by
  have h : angle j = 2 * (π*j.val/n) := by unfold angle; ring
  rw [eigen, h, Real.cos_two_mul']
  linear_combination 2 * Real.sin_sq_add_cos_sq (π*j.val/n)

/-- Works on all nonempty rings including the loop and the doubled edge. -/
theorem lap_mode (j i : ZMod n) :
    lap (mode j) i = (eigen j : ℂ) * mode j i := by
  rw [lap, sub_eq_add_neg i, mode_shift, mode_shift]
  have h : mode j (-1) + mode j 1 = 2 * (Real.cos (angle j) : ℂ) := by
    simpa only [mode, mul_neg, mul_one] using character_pair j
  unfold eigen
  push_cast
  rw [← Complex.ofReal_cos, ← h]
  ring

theorem graph_mode (g : ℝ) (j i : ZMod n) :
    graph g (mode j) i = ((1 + g*eigen j : ℝ) : ℂ) * mode j i := by
  rw [graph, lap_mode]
  push_cast
  ring

theorem mode_period_iff (j d : ZMod n) :
    (∀ i, mode j (i+d) = mode j i) ↔ j*d = 0 := by
  constructor
  · intro h
    have he := h 0
    rw [zero_add] at he
    simpa only [mul_zero] using ZMod.injective_stdAddChar he
  · intro h i
    rw [mode_shift, show mode j d = 1 by simp [mode,h], mul_one]

theorem deck_fixed (j : ZMod 12) :
    (∀ i, mode j (i+3) = mode j i) ↔ j = 0 ∨ j = 4 ∨ j = 8 := by
  rw [mode_period_iff]
  revert j
  decide

theorem alternating {m : ℕ} [NeZero (2*m)] :
    let j : ZMod (2*m) := m
    (∀ i, mode j (i+1) = -mode j i) ∧ eigen j = -4 := by
  have hm : m ≠ 0 := by
    intro h
    exact NeZero.ne (2*m) (by rw [h, mul_zero])
  have hlt : m < 2*m := by omega
  have ha : angle (m : ZMod (2*m)) = π := by
    rw [angle, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    push_cast
    field_simp
  constructor
  · intro i
    rw [mode_shift, show mode (m : ZMod (2*m)) 1 = -1 by
      rw [mode, mul_one, mode_phase, ha, Complex.exp_pi_mul_I], mul_neg_one]
  · norm_num [eigen, ha]

/-! Completeness and support of the periodic sectors. -/

theorem character_sum (t : ZMod n) :
    ∑ j : ZMod n, mode j t = if t = 0 then (n : ℂ) else 0 := by
  simp only [mode, mul_comm _ t]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

def coefficient (x : State n) (j : ZMod n) : ℂ :=
  (n : ℂ)⁻¹ * ∑ i, mode j (-i) * x i

theorem coefficient_mode (j k : ZMod n) :
    coefficient (mode k) j = if j = k then 1 else 0 := by
  have h (i : ZMod n) : mode j (-i) * mode k i = mode i (k-j) := by
    simp only [mode, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [coefficient, h, character_sum, sub_eq_zero, eq_comm (a := k)]
  split <;> simp [NeZero.ne n]

theorem reconstruction (x : State n) (i : ZMod n) :
    ∑ j, mode j i * coefficient x j = x i := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  simp only [coefficient, mul_left_comm (mode _ i) (n : ℂ)⁻¹, ← Finset.mul_sum]
  simp only [Finset.mul_sum _ _ (mode _ i), ← mul_assoc, ← mode_shift]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, character_sum, ← sub_eq_add_neg, sub_eq_zero,
    ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact inv_mul_cancel_left₀ hn (x i)

theorem period_iff_support (x : State n) (d : ZMod n) :
    (∀ i, x (i+d) = x i) ↔ (∀ j, coefficient x j ≠ 0 → j*d = 0) := by
  constructor
  · intro h j hne
    have he : mode j (-d) * coefficient x j = 1 * coefficient x j := by
      rw [one_mul, coefficient, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight d)
        (fun i => mode j (-i) * x i))
      apply Finset.sum_congr rfl
      intro i _
      change _ = mode j (-(i+d)) * x (i+d)
      rw [h, neg_add_rev, mode_shift, mul_assoc]
    have hm := mul_right_cancel₀ hne he
    rw [mode, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := n))] at hm
    simpa using ZMod.injective_stdAddChar hm
  · intro h i
    rw [← reconstruction x (i+d), ← reconstruction x i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hz : coefficient x j = 0
    · simp [hz]
    · rw [(mode_period_iff j d).mpr (h j hz)]

theorem three_of_twelve (x : State 12) :
    (∀ i, x (i+3) = x i) ↔ (∀ j, coefficient x j ≠ 0 → j = 0 ∨ j = 4 ∨ j = 8) := by
  rw [period_iff_support]
  simp only [← deck_fixed, mode_period_iff]

/-! The q-fold lift, without any norm rescaling. -/

variable {d q : ℕ} [NeZero d] [NeZero q]

theorem mode_lift (j : ZMod d) :
    Cover.pull (q*d) (mode j) = mode ((q*j.val : ℕ) : ZMod (q*d)) := by
  funext i
  change ZMod.stdAddChar (j * (i.val : ZMod d)) =
    ZMod.stdAddChar (((q*j.val : ℕ) : ZMod (q*d)) * i)
  conv_lhs => rw [← ZMod.natCast_zmod_val j]
  conv_rhs => rw [← ZMod.natCast_zmod_val i]
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  push_cast
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

theorem eigen_lift (j : ZMod d) :
    eigen ((q*j.val : ℕ) : ZMod (q*d)) = eigen j := by
  have h := congrFun (Cover.lap_cover (dvd_mul_left d q) (mode j)) 0
  rw [mode_lift, lap_mode, mode_origin, mul_one] at h
  have hx : Cover.pull (q*d) (lap (mode j)) 0 = (eigen j : ℂ) := by
    simp only [Cover.pull, ZMod.val_zero, Nat.cast_zero, lap_mode, mode_origin, mul_one]
  exact Complex.ofReal_injective (h.trans hx)

theorem eigen_neg (j : ZMod n) : eigen (-j) = eigen j := by
  have h := character_pair (-j)
  rw [neg_neg, add_comm, character_pair] at h
  have he := Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h)
  rw [eigen, eigen, he]

/-- Values indexed by frequency, including all multiplicities. -/
def table12 (j : ZMod 12) : ℝ :=
  match j.val with
  | 0 => 0
  | 1 | 11 => -2 + Real.sqrt 3
  | 2 | 10 => -1
  | 3 | 9 => -2
  | 4 | 8 => -3
  | 5 | 7 => -2 - Real.sqrt 3
  | _ => -4

theorem spectrum_twelve (j : ZMod 12) : eigen j = table12 j := by
  have h1 : eigen (1 : ZMod 12) = -2 + Real.sqrt 3 := by
    have ha : angle (1 : ZMod 12) = π/6 := by
      change 2*π*((1 : ℕ) : ℝ)/(12 : ℕ) = _
      push_cast
      ring
    rw [eigen, ha, Real.cos_pi_div_six]
    ring
  have h2 : eigen (2 : ZMod 12) = -1 := by
    have ha : angle (2 : ZMod 12) = π/3 := by
      change 2*π*((2 : ℕ) : ℝ)/(12 : ℕ) = _
      push_cast
      ring
    rw [eigen, ha, Real.cos_pi_div_three]
    ring
  have h3 : eigen (3 : ZMod 12) = -2 := by
    have ha : angle (3 : ZMod 12) = π/2 := by
      change 2*π*((3 : ℕ) : ℝ)/(12 : ℕ) = _
      push_cast
      ring
    rw [eigen, ha, Real.cos_pi_div_two]
    ring
  have h4 : eigen (4 : ZMod 12) = -3 := by
    have ha : angle (4 : ZMod 12) = π - π/3 := by
      change 2*π*((4 : ℕ) : ℝ)/(12 : ℕ) = _
      push_cast
      ring
    rw [eigen, ha, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have h5 : eigen (5 : ZMod 12) = -2 - Real.sqrt 3 := by
    have ha : angle (5 : ZMod 12) = π - π/6 := by
      change 2*π*((5 : ℕ) : ℝ)/(12 : ℕ) = _
      push_cast
      ring
    rw [eigen, ha, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = -5 ∨ j = -4 ∨ j = -3 ∨ j = -2 ∨ j = -1 := by revert j; decide
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change eigen _ = 0
    norm_num [eigen, angle]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact (alternating (m:=6)).2
  · exact (eigen_neg _).trans h5
  · exact (eigen_neg _).trans h4
  · exact (eigen_neg _).trans h3
  · exact (eigen_neg _).trans h2
  · exact (eigen_neg _).trans h1

end TriOctagon.Spectrum
