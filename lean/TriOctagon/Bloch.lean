module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # NRG larger-ring Bloch obstruction at a period-three background -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bloch
open scoped ComplexConjugate Real
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- The synchronized row stencil on one Bloch cell, with the backwards boundary phase. -/
def phase (l : ℝ) (z : ℂ) : Mat :=
  !![1-2*l,l,l*conj z; l,1-2*l,l; l*z,l,1-2*l]

/-- R⁻¹ Hᵣ(z) R after canceling the positive radii. -/
def weighted (a b c g : ℝ) (z : ℂ) : Mat :=
  !![((1-g*(b+c)/a : ℝ):ℂ), ((g*b/a : ℝ):ℂ), ((g*c/a : ℝ):ℂ)*conj z;
      ((g*a/b : ℝ):ℂ), ((1-g*(a+c)/b : ℝ):ℂ), ((g*c/b : ℝ):ℂ);
      ((g*a/c : ℝ):ℂ)*z, ((g*b/c : ℝ):ℂ), ((1-g*(a+b)/c : ℝ):ℂ)]

def block (a b c g l : ℝ) (z : ℂ) := phase l z * weighted a b c g z

def middle (M : Mat) := M 0 0*M 1 1 + M 1 1*M 2 2 + M 2 2*M 0 0 -
  M 0 1*M 1 0 - M 1 2*M 2 1 - M 2 0*M 0 2

theorem coefficient (M : Mat) :
    M.charpoly.eval 1 - M.charpoly.eval (-1) = 2 + 2*middle M := by
  rw [Matrix.eval_charpoly, Matrix.eval_charpoly, Matrix.det_fin_three, Matrix.det_fin_three]
  norm_num [middle, Matrix.scalar_apply, Matrix.diagonal_apply]
  ring

private theorem real_product (m : Multiset ℂ) (h : ∀ z ∈ m, z.im = 0)
    (x : ℂ) (hx : x.im = 0) : (m.map (x - ·)).prod.im = 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hm := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.map_cons, Multiset.prod_cons, Complex.mul_im,
      Complex.sub_im, ha, hx, hm]
    ring

theorem obstruction (M : Mat) (h : (middle M).im ≠ 0) :
    ∃ w ∈ spectrum ℂ M, w.im ≠ 0 := by
  by_contra! ht
  have he (x : ℂ) (hx : x.im = 0) : (M.charpoly.eval x).im = 0 := by
    rw [(IsAlgClosed.splits M.charpoly).eval_eq_prod_roots_of_monic M.charpoly_monic]
    apply real_product _ _ x hx
    intro z hz
    exact ht z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hz))
  have hm := congrArg Complex.im (coefficient M)
  rw [Complex.sub_im, he 1 (by simp), he (-1) (by simp)] at hm
  norm_num [Complex.mul_im] at hm
  exact h (by linarith)

def gamma (a b c g l : ℝ) :=
  l*g*(l*(1+3*g)-g)*(a-b)*(a-c)*(b-c)/(a*b*c)

set_option maxHeartbeats 1400000 in
theorem imaginary {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (g l : ℝ) (z : ℂ) :
    (middle (block a b c g l z)).im = -gamma a b c g l * z.im := by
  simp [middle, block, weighted, phase, Matrix.mul_apply, Fin.sum_univ_succ, Complex.mul_im,
    Complex.mul_re, gamma]
  field_simp
  ring

theorem complex_mode {a b c g l : ℝ} {z : ℂ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgl : g*l*(l*(1+3*g)-g) ≠ 0) (hz : z.im ≠ 0) :
    ∃ w ∈ spectrum ℂ (block a b c g l z), w.im ≠ 0 := by
  apply obstruction
  rw [imaginary ha hb hc, gamma, mul_comm l g]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hgl (sub_ne_zero.mpr hab)) (sub_ne_zero.mpr hac))
      (sub_ne_zero.mpr hbc)) (by positivity))) hz

/-- The m = 1 cell character suffices for every 3q-ring with q ≥ 3. -/
theorem larger_ring {a b c g l : ℝ} {q : ℕ} (hq : 3 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgl : g*l*(l*(1+3*g)-g) ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^q = 1 ∧ ∃ w ∈ spectrum ℂ (block a b c g l z), w.im ≠ 0 := by
  have hq' : (2:ℝ) < q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) := by linarith
  let θ : ℝ := 2*π/q
  have hθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by unfold θ; positivity)
    ((div_lt_iff₀ hp).mpr (by nlinarith [Real.pi_pos]))
  refine ⟨Complex.exp (θ * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_,
    complex_mode ha hb hc hab hac hbc hgl ?_⟩
  · rw [← Complex.exp_natCast_mul]
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    rw [show (q:ℂ)*(θ*Complex.I) = 2*(π:ℂ)*Complex.I by unfold θ; push_cast; field_simp]
    exact Complex.exp_two_pi_mul_I
  · simpa [Complex.exp_im] using hθ.ne'

abbrev Cell := Fin 3 → ℂ

/-- Extension to all cells. Only the two bonds crossing the cell wall change index. -/
def stencil (A : Mat) (f : ℤ → Cell) (n : ℤ) (i : Fin 3) : ℂ :=
  A i 0 * f (if i = 2 then n+1 else n) 0 + A i 1 * f n 1 +
    A i 2 * f (if i = 0 then n-1 else n) 2

def wave (z : ℂ) (v : Cell) (n : ℤ) (i : Fin 3) := z^n*v i

theorem lift_block {z : ℂ} (hz : ‖z‖ = 1) (a b c g l : ℝ) (v : Cell) :
    stencil (phase l 1) (stencil (weighted a b c g 1) (wave z v)) =
      wave z ((block a b c g l z).mulVec v) := by
  have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz]; norm_num)
  have h (A B : Mat) (hab : ∀ i j, B i j =
        if i = 2 ∧ j = 0 then A i j*z else if i = 0 ∧ j = 2 then A i j*conj z else A i j)
      (u : Cell) : stencil A (wave z u) = wave z (B.mulVec u) := by
    funext n i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;>
      norm_num [stencil,wave,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hab,
        zpow_add₀ hn,zpow_sub₀ hn,div_eq_mul_inv,Complex.inv_eq_conj hz] <;> ring
  have h₁ := h (weighted a b c g 1) (weighted a b c g z) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [weighted]) v
  have h₂ := h (phase l 1) (phase l z) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [phase]) ((weighted a b c g z).mulVec v)
  rw [h₁, h₂, block, Matrix.mulVec_mulVec]

theorem ring_mode {a b c g l : ℝ} {q : ℕ} (hq : 3 ≤ q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgl : g*l*(l*(1+3*g)-g) ≠ 0) :
    ∃ w : ℂ, w.im ≠ 0 ∧ ∃ f : ℤ → Cell, f ≠ 0 ∧ Function.Periodic f (q : ℤ) ∧
      stencil (phase l 1) (stencil (weighted a b c g 1) f) = w • f := by
  obtain ⟨z,hz,hqz,w,hw,hi⟩ := larger_ring hq ha hb hc hab hac hbc hgl
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hw
  obtain ⟨v,hv,hv0⟩ := hw.exists_hasEigenvector
  have he : (block a b c g l z).mulVec v = w • v := Module.End.mem_eigenspace_iff.mp hv
  refine ⟨w,hi,wave z v,?_,?_,?_⟩
  · intro h
    apply hv0
    funext i
    simpa [wave] using congrFun (congrFun h 0) i
  · intro n
    funext i
    have hn := norm_ne_zero_iff.mp (show ‖z‖ ≠ 0 by rw [hz]; norm_num)
    simp [wave,zpow_add₀ hn,hqz]
  · rw [lift_block hz,he]
    funext n i
    simp [wave,mul_left_comm]

end TriOctagon.Bloch
