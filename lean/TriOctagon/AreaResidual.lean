module

public import TriOctagon.AreaRounding

/-! AX01 bilinear residual on the area cancellation examples. Real parts of
the component squares are positive here. Integer units are 2⁻¹⁰⁶ so that
even the smallest squared difference is on the grid. -/
@[expose] public section
namespace TriOctagon.AreaRounding
open AxialLedger ObserverClock

/-- Check a dyadic input and output on a positive normal grid.
A value a corresponds to a · 2⁻¹⁰⁶. No subnormal numbers are used. -/
def checked (a : ℕ) : Bool :=
  let u := spacing a
  let w := round a
  let err := a-w+(w-a)
  if a < 2^52 then decide (0 < a ∧ w = a) else
  decide (u = 2^(u.log2) ∧ u.log2 ≤ 60 ∧
    2^52*u ≤ a ∧ a < 2^53*u ∧ w%u = 0 ∧
    2*err ≤ u ∧ (2*err = u → (w/u)%2 = 0))

def over (f : Site → ℕ) := f 0 + f 1 + f 2
def xx (n : ℕ) (i : Site) := mul (x n i) (x n i)
def yy (n : ℕ) (i : Site) := mul (y n i) (y n i)
def xy (n : ℕ) (i : Site) := mul (x n i) (y n i)

def sumX (n : ℕ) := round (over (xx n)*q)
def sumY (n : ℕ) := round (over (yy n)*q)
def sumXY (n : ℕ) := round (over (xy n)*q)
def intensity (n : ℕ) := round (sumX n + sumY n)
def realPart (n : ℕ) := over (fun i => xx n i - yy n i)
def imagPart (n : ℕ) := 2 * sumXY n

/-- Input to the final compensated sum, in units of 2⁻¹⁰⁶.
Both large squares have inputs on the 2⁻⁵³ grid. -/
def residual (n : ℕ) : ℤ :=
  (round ((intensity n/q)^2) : ℤ) - (realPart n : ℤ)^2 - round ((imagPart n/q)^2)

def checks (n : ℕ) : Bool :=
  [0,1,2].all (fun i : Site =>
    decide (valid (x n i) (x n i) ∧ valid (y n i) (y n i) ∧
      valid (x n i) (y n i) ∧ xx n i = yy n i + 2*D n)) &&
  [over (xx n)*q, over (yy n)*q, over (xy n)*q, sumX n + sumY n,
    (intensity n/q)^2, (imagPart n/q)^2].all checked &&
  [2*D n*q, realPart n*q, (realPart n)^2, imagPart n].all
    (fun a => checked a && decide (round a = a)) &&
  decide (intensity n % q = 0 ∧ imagPart n % q = 0)

set_option maxHeartbeats 2000000 in
/-- The two large rounded squares cancel. The exact surviving square
is representable. This models the compensated sum by rounding the true
sum of the rounded terms once. -/
theorem survives (n : ℕ) (lo : 28 ≤ n) (hi : n ≤ 52) :
    checks n = true ∧ intensity n = imagPart n ∧ realPart n = 6*D n ∧
    residual n = -36 * (D n : ℤ)^2 ∧ residual n < 0 := by
  have h : ∀ t : Fin 25, let k := 28+t.val;
      checks k = true ∧ intensity k = imagPart k ∧ realPart k = 6*D k ∧
      residual k = -36 * (D k : ℤ)^2 ∧ residual k < 0 := by decide +kernel
  have hh := h ⟨n-28, by omega⟩
  simpa only [show 28+(n-28) = n by omega] using hh

end TriOctagon.AreaRounding
