module

public import TriOctagon.Readouts

/-!
# Exact component balance and edge-once total

INT-01, native intensity. The quantity b is the full prestage increment
before the simultaneous phase kicks. Exchange is one algebraic choice.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Budget
open Readouts Native
open scoped ComplexConjugate

abbrev Site := ZMod 3
def s (z : Triad) (i : Site) := Complex.normSq (z i)
def S (z : Triad) (i j : Site) := (conj (z i) * z j).re
def D (z : Triad) (i j : Site) := Complex.normSq (z i - z j)
def J (g : ℝ) (z : Triad) (i j : Site) := g * (s z i - s z j)
def h (k : Wells 3) (z : Triad) : Triad := fun i => ((k i - s z i : ℝ) : ℂ) * z i
def b (eps g : ℝ) (k : Wells 3) (z : Triad) : Triad := pre eps g k z - z

theorem mismatch (z : Triad) (i j : Site) :
    D z i j = s z i + s z j - 2 * S z i j := by
  simp only [D, s, S, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem mismatch_swap (z : Triad) (i j : Site) : D z j i = D z i j := by
  rw [D, D, ← neg_sub, Complex.normSq_neg]

theorem exchange_antisymmetric (g : ℝ) (z : Triad) (i j : Site) :
    J g z j i = -J g z i j := by unfold J; ring

theorem edge (g : ℝ) (z : Triad) (i j : Site) :
    2*g*(S z i j - s z i) = -J g z i j - g * D z i j := by
  rw [mismatch, J]
  ring

theorem increment (eps g : ℝ) (k : Wells 3) (z : Triad) (i : Site) :
    b eps g k z i = (eps : ℂ) * h k z i + (g : ℂ) * lap z i := by
  simp only [b, Pi.sub_apply, pre, h, s, ← Complex.ofReal_pow, Complex.sq_norm,
    Complex.ofReal_sub]
  ring

theorem square_identity (z d : ℂ) :
    Complex.normSq (z+d) - Complex.normSq z =
      2*(conj z * d).re + Complex.normSq d := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem component (eps g l : ℝ) (k : Wells 3) (z : Triad) (i : Site) :
    s (step eps g l k z) i - s z i =
    2 * eps * s z i * (k i - s z i) +
      2 * g * ((S z i (i-1) - s z i) + (S z i (i+1) - s z i)) +
      Complex.normSq (b eps g k z i) := by
  have hs : s (step eps g l k z) i = Complex.normSq (z i + b eps g k z i) := by
    rw [s, ← Complex.sq_norm, norm_step, Complex.sq_norm, b, Pi.sub_apply, add_sub_cancel]
  rw [hs]
  change Complex.normSq _ - Complex.normSq _ = _
  rw [square_identity]
  apply congrArg (· + _)
  rw [increment]
  simp only [h, s, S, lap, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_im,
    Complex.conj_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem component_exchange (eps g l : ℝ) (k : Wells 3) (z : Triad) (i : Site) :
    s (step eps g l k z) i - s z i =
      -(J g z i (i-1) + J g z i (i+1)) + 2*eps*s z i*(k i - s z i) -
      g*(D z i (i-1) + D z i (i+1)) + Complex.normSq (b eps g k z i) := by
  rw [component]
  linarith only [edge g z i (i-1), edge g z i (i+1)]

theorem total (eps g l : ℝ) (k : Wells 3) (z : Triad) :
    intensity (step eps g l k z) - intensity z =
      2*eps*onsite k z - 2*g*(D z 0 1 + D z 0 2 + D z 1 2) + intensity (b eps g k z) := by
  have he : spread z = D z 0 1 + D z 0 2 + D z 1 2 := by
    change D z 0 1 + D z 1 2 + D z 2 0 = _
    rw [mismatch_swap z 0 2, add_right_comm]
  rw [intensity_budget, he]
  rfl

theorem lap_square (z : Triad) : intensity (lap z) = 3 * spread z := by
  have h0 : (0 : Site) - 1 = 2 := by decide
  have h1 : (1 : Site) + 1 = 2 := by decide
  have h2 : (2 : Site) - 1 = 1 := by decide
  have h3 : (2 : Site) + 1 = 0 := by decide
  simp only [intensity, spread, lap, h0, h1, h2, h3, sub_self, zero_add,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

def pairing (x y : Triad) : ℝ :=
  (conj (x 0)*y 0).re + (conj (x 1)*y 1).re + (conj (x 2)*y 2).re

theorem increment_square (eps g : ℝ) (k : Wells 3) (z : Triad) :
    intensity (b eps g k z) =
      eps^2 * intensity (h k z) + 2*eps*g * pairing (h k z) (lap z) +
      g^2 * intensity (lap z) := by
  have hi (i : Site) : Complex.normSq (b eps g k z i) =
      eps^2 * Complex.normSq (h k z i) + 2*eps*g * (conj (h k z i)*lap z i).re +
      g^2 * Complex.normSq (lap z i) := by
    rw [increment]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_im, Complex.conj_re,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp only [intensity, pairing, hi]
  ring

/-- A common circulation changes none of the three divergences. -/
theorem circulation (ab bc ca a : ℝ) :
    ((ab+a)-(ca+a), (bc+a)-(ab+a), (ca+a)-(bc+a)) = (ab-ca, bc-ab, ca-bc) := by
  simp

theorem distinct_from_area :
    (Readouts.area 2 1 = 0 ∧ Complex.normSq 2 - Complex.normSq 1 ≠ 0) ∧
    (Readouts.area 1 Complex.I ≠ 0 ∧ Complex.normSq 1 - Complex.normSq Complex.I = 0) := by
  norm_num [Readouts.area, Complex.normSq_apply]

end TriOctagon.Budget
