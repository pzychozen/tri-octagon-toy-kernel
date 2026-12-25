module

public import TriOctagon.AreaForecast
public import TriOctagon.ObserverClock

/-! A checked-binary64 limitation of AX01, near 1. Units on the input
and output grids are 2⁻⁵³. The exact product uses squared grid units.
Only the two products and the cancelling subtraction in each area
enter this calculation. The final difference of equal operands is exact. -/
@[expose] public section
namespace TriOctagon.AreaRounding
open Native AxialLedger ObserverClock Readouts

def q : ℕ := 2^53
def D (n : ℕ) := 2^(53-n)
def x (n : ℕ) (i : Site) := q + i.val * D n
def y (n : ℕ) (i : Site) := x n i - D n

/-- All operands are in [1/2,2). The grid spacing doubles at 1. -/
def gap (a b : ℕ) := if a < q*b then 1 else 2
def normal (a b : ℕ) :=
  let u := gap a b
  2^52*u*b ≤ a ∧ a < 2^53*u*b
def exactInput (a : ℕ) := normal a 1 ∧ a % gap a 1 = 0

def mul (a b : ℕ) :=
  let u := gap (a*b) q
  nearest (a*b) (q*u) * u

/-- Both the binade test and the distance/parity rule are checked
independently of the quotient-remainder algorithm. -/
def valid (a b : ℕ) :=
  let u := gap (a*b) q
  let w := mul a b
  let err := w*q - a*b + (a*b - w*q)
  normal (a*b) q ∧ exactInput w ∧ w % u = 0 ∧
    2*err ≤ q*u ∧ (2*err = q*u → (w/u)%2 = 0)

def zeroPair (n : ℕ) (i j : Site) :=
  mul (x n i) (y n j) = mul (x n j) (y n i)

instance (a b : ℕ) : Decidable (normal a b) := by unfold normal; infer_instance
instance (a : ℕ) : Decidable (exactInput a) := by unfold exactInput; infer_instance
instance (a b : ℕ) : Decidable (valid a b) := by unfold valid; infer_instance
instance (n : ℕ) (i j : Site) : Decidable (zeroPair n i j) := by unfold zeroPair; infer_instance

set_option maxHeartbeats 2000000 in
theorem sweep (n : ℕ) (lo : 26 ≤ n) (hi : n ≤ 52) (i j : Site) :
    exactInput (x n i) ∧ exactInput (y n j) ∧ valid (x n i) (y n j) ∧
    (i ≠ j → (zeroPair n i j ↔ 27 ≤ n)) := by
  have h : ∀ t : Fin 27, ∀ a b : Site,
      exactInput (x (26+t.val) a) ∧ exactInput (y (26+t.val) b) ∧
      valid (x (26+t.val) a) (y (26+t.val) b) ∧
      (a = b ∨ (zeroPair (26+t.val) a b ↔ 27 ≤ 26+t.val)) := by decide +kernel
  have hh := h ⟨n-26, by omega⟩ i j
  change exactInput (x (26+(n-26)) i) ∧ exactInput (y (26+(n-26)) j) ∧ valid (x (26+(n-26)) i) (y (26+(n-26)) j) ∧ (i = j ∨ (zeroPair (26+(n-26)) i j ↔ 27 ≤ 26+(n-26))) at hh
  rw [show 26+(n-26) = n by omega] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.resolve_left⟩

noncomputable section

def sample (n : ℕ) : Tri := fun j =>
  ⟨(x n j : ℝ)/q, (y n j : ℝ)/q⟩

theorem area_value (n : ℕ) (i j : Site) :
    A (sample n) i j = ((j.val : ℝ) - i.val) * ((D n : ℝ)/q)^2 := by
  have hd : D n ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le 53 n)
  have hx (k : Site) : D n ≤ x n k := hd.trans (Nat.le_add_right _ _)
  simp only [A,area,sample,y,Nat.cast_sub (hx i),Nat.cast_sub (hx j)]
  simp only [x,Nat.cast_add,Nat.cast_mul]
  ring

/-- Every off-diagonal area is nonzero in exact arithmetic, while the
two separately rounded products coincide for all nine entries. -/
theorem collapse (n : ℕ) (lo : 27 ≤ n) (hi : n ≤ 52) :
    AreaFibre.Separated (sample n) ∧ ∀ i j : Site, zeroPair n i j := by
  constructor
  · intro i j hij
    rw [area_value]
    have hv : (j.val : ℝ) ≠ i.val := by exact_mod_cast (Fin.val_ne_of_ne hij.symm)
    exact mul_ne_zero (sub_ne_zero.mpr hv) (by unfold D q; positivity)
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    exact ((sweep n (by omega) hi i j).2.2.2 hij).mpr lo

end
end TriOctagon.AreaRounding
