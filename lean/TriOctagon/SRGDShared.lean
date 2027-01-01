module

public import Std

/-!
# Moving observers shared by two histories

A common isometry preserves the synchronous scalar inner product.
The cross terms need not be stationary. The seven Cauchy bounds at
the end are explicit hypotheses with the same integer scale.
-/

@[expose] public section
namespace TriOctagon.SRGDShared
open Lean.Grind Std
variable {R : Type} [CommRing R]

def delta (p : Nat → R) (t : Nat) := p (t+1)-p t
def plus (p q : Nat → R) (t : Nat) := p t + q t

theorem split (p q : Nat → R) : delta (plus p q) = plus (delta p) (delta q) := by
  funext t
  simp only [delta,plus]
  grind

def six (p : Nat → R) := delta (delta (delta (delta (delta (delta p)))))

-- H(t,s) is the cross inner product. A left difference also
-- shifts the second time one step in the product rule.
def dx (H : Nat → Nat → R) (t s : Nat) := H (t+1) (s+1)-H t (s+1)
def dy (H : Nat → Nat → R) (t s : Nat) := H t (s+1)-H t s

def times (op : (Nat → Nat → R) → Nat → Nat → R) (H : Nat → Nat → R) :
    Nat → Nat → Nat → R
  | 0 => H
  | k+1 => op (times op H k)

theorem commute (H : Nat → Nat → R) : dy (dx H) = dx (dy H) := by
  funext i j
  simp only [dy,dx]
  grind

theorem iter_commute (H : Nat → Nat → R) (i : Nat) :
    dy (times dx H i) = times dx (dy H) i := by
  induction i with
  | zero => rfl
  | succ k ih => simp only [times,commute,ih]

def row (H : Nat → Nat → R) (i j t : Nat) := times dx (times dy H j) i t t

theorem step (H : Nat → Nat → R) (i j : Nat) :
    delta (row H i j) = plus (row H (i+1) j) (row H i (j+1)) := by
  funext t
  unfold delta plus row
  simp only [times,← iter_commute]
  unfold dx dy
  grind

theorem sixth_product (H : Nat → Nat → R) (t : Nat) :
    six (fun j => H j j) t =
      row H 0 6 t + 6*row H 1 5 t + 15*row H 2 4 t + 20*row H 3 3 t +
      15*row H 4 2 t + 6*row H 5 1 t + row H 6 0 t := by
  change six (row H 0 0) t = _
  simp only [six,step,split]
  simp only [plus]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
-- Applied both to H and to -H. The seven premises are Cauchy bounds,
-- in scale 10^14, supplied by the interval computation.
theorem cross_cap (H : Nat → Nat → R) (t : Nat)
    (a : row H 0 6 t ≤ 10000000*411)
    (b : row H 1 5 t ≤ 1195078*1952)
    (c : row H 2 4 t ≤ 221777*9310)
    (d : row H 3 3 t ≤ 44838*44838)
    (e : row H 4 2 t ≤ 9310*221777)
    (f : row H 5 1 t ≤ 1952*1195078)
    (g : row H 6 0 t ≤ 411*10000000) :
    six (fun i => H i i) t ≤ 138364748052 := by
  rw [sixth_product]
  grind

/-- Both signs follow from two-sided bounds on the mixed terms. The
scaling is the same 10^14 as in cross_cap. -/
theorem signed_cap (H : Nat → Nat → R) (t : Nat)
    (a : -10000000*411 ≤ row H 0 6 t ∧ row H 0 6 t ≤ 10000000*411)
    (b : -1195078*1952 ≤ row H 1 5 t ∧ row H 1 5 t ≤ 1195078*1952)
    (c : -221777*9310 ≤ row H 2 4 t ∧ row H 2 4 t ≤ 221777*9310)
    (d : -44838*44838 ≤ row H 3 3 t ∧ row H 3 3 t ≤ 44838*44838)
    (e : -9310*221777 ≤ row H 4 2 t ∧ row H 4 2 t ≤ 9310*221777)
    (f : -1952*1195078 ≤ row H 5 1 t ∧ row H 5 1 t ≤ 1952*1195078)
    (g : -411*10000000 ≤ row H 6 0 t ∧ row H 6 0 t ≤ 411*10000000) :
    -138364748052 ≤ six (fun i => H i i) t ∧
    six (fun i => H i i) t ≤ 138364748052 := by
  rw [sixth_product]
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem six_formula (p : Nat → R) (t : Nat) :
    six p t = p t - 6*p (t+1) + 15*p (t+2) - 20*p (t+3) +
      15*p (t+4) - 6*p (t+5) + p (t+6) := by
  simp only [six,delta]
  grind

/-- With a pointwise allowance δ on seven synchronous observations,
their sixth difference can change by at most 64δ. -/
theorem distortion (p q : Nat → R) (t : Nat) (δ cap : R)
    (err : ∀ j, j ≤ 6 → -δ ≤ p (t+j)-q (t+j) ∧ p (t+j)-q (t+j) ≤ δ)
    (target : -cap ≤ six q t ∧ six q t ≤ cap) :
    -(cap+64*δ) ≤ six p t ∧ six p t ≤ cap+64*δ := by
  have h0 := err 0 (by decide)
  have h1 := err 1 (by decide)
  have h2 := err 2 (by decide)
  have h3 := err 3 (by decide)
  have h4 := err 4 (by decide)
  have h5 := err 5 (by decide)
  have h6 := err 6 (by decide)
  rw [six_formula] at target ⊢
  grind

/-- Conditional minimum distortion for a reading at least 0.00203073
in magnitude after six differences. Inputs are in units of 10^(-14). -/
theorem minimum_distortion (p q : Nat → R) (t : Nat) (δ : R)
    (err : ∀ j, j ≤ 6 → -δ ≤ p (t+j)-q (t+j) ∧ p (t+j)-q (t+j) ≤ δ)
    (target : -138364748052 ≤ six q t ∧ six q t ≤ 138364748052)
    (data : 203073000000 ≤ six p t ∨ six p t ≤ -203073000000) :
    1011066436 < δ := by
  have h := distortion p q t δ 138364748052 err target
  grind

end TriOctagon.SRGDShared
