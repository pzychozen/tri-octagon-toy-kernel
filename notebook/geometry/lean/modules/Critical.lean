import Origins
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
The unordered optimizing origins are a rotated and dilated copy of the
critical set of the monic cubic with the three sites as roots.
-/
noncomputable section
namespace TriOctagon.VesicaCritical
open Readouts VesicaOrigins

def cubic (z : Triad) (q : ℂ) := (q-z 0) * (q-z 1) * (q-z 2)

def slope (z : Triad) (q : ℂ) :=
  (q-z 0)*(q-z 1) + (q-z 1)*(q-z 2) + (q-z 2)*(q-z 0)

theorem differentiate (z : Triad) (q : ℂ) :
    HasDerivAt (cubic z) (slope z q) q := by
  have f (i : ZMod 3) : HasDerivAt (fun p : ℂ => p-z i) 1 q :=
    (hasDerivAt_id' q).sub_const (z i)
  have h := ((f 0).mul (f 1)).mul (f 2)
  convert h using 1
  · rfl
  simp only [slope, Pi.mul_apply]
  ring

theorem derivative (z : Triad) (q : ℂ) : deriv (cubic z) q = slope z q :=
  (differentiate z q).deriv

theorem centered (z : Triad) (q : ℂ) :
    slope z q = 3 * (q - Graph.mean z)^2 + 3/2 * delta z := by
  unfold slope delta Graph.mean Graph.total bilinear
  ring

def turn : ℂ := Complex.I * Real.sqrt 2

def forward (z : Triad) (q : ℂ) := Graph.mean z + turn*(q-Graph.mean z)
def backward (z : Triad) (o : ℂ) := Graph.mean z - turn/2*(o-Graph.mean z)

theorem turn_sq : turn ^ 2 = -2 := by
  rw [turn, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem forward_backward (z : Triad) (o : ℂ) : forward z (backward z o) = o := by
  unfold forward backward
  linear_combination -(o - Graph.mean z)/2 * turn_sq

theorem backward_forward (z : Triad) (q : ℂ) : backward z (forward z q) = q := by
  unfold forward backward
  linear_combination -(q - Graph.mean z)/2 * turn_sq

theorem rotate (z : Triad) (q : ℂ) :
    bilinear (view z (forward z q)) = -2 * slope z q := by
  rw [complete, centered, forward, add_sub_cancel_left, mul_pow, turn_sq]
  ring

theorem critical_iff (z : Triad) (h : ¬ collapsed z) (q : ℂ) :
    deriv (cubic z) q = 0 ↔ optimal z (forward z q) := by
  rw [derivative, classify, ← all_roots, rotate]
  simp [h]

theorem origin_iff (z : Triad) (h : ¬ collapsed z) (o : ℂ) :
    optimal z o ↔ deriv (cubic z) (backward z o) = 0 := by
  rw [critical_iff _ h, forward_backward]

def correspondence (z : Triad) (h : ¬ collapsed z) :
    {q : ℂ // deriv (cubic z) q = 0} ≃ {o : ℂ // optimal z o} where
  toFun q := ⟨forward z q.val, (critical_iff z h q.val).mp q.property⟩
  invFun o := ⟨backward z o.val, (origin_iff z h o.val).mp o.property⟩
  left_inv q := Subtype.ext (backward_forward z q.val)
  right_inv o := Subtype.ext (forward_backward z o.val)

#print axioms critical_iff
#print axioms origin_iff
#print axioms correspondence

end TriOctagon.VesicaCritical
