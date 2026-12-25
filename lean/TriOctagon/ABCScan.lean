module

public import TriOctagon.ABCFormula
public import TriOctagon.ABCConstants
public import TriOctagon.ABCRecords
public import TriOctagon.ABCTail

/-! Three independent sweeps of the same expression. The slope uses coordinate 0
as a scalar parameter. The third pass differentiates the input after scaling. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep
open Boxes StripJet

instance : One Jet := ⟨fixed (int 1)⟩
instance : Zero Jet := ⟨fixed (int 0)⟩
instance : Div Jet := ⟨fun x y => x * y.inv⟩

def coeff (s : Bool) (i : ℕ) := over (int ((-1)^(i+1))) (Nat.factorial (2*i+if s then 3 else 2))
def series (s : Bool) (w : Box) : ℕ → ℕ → Box × Box
  | _, 0 => (int 0,int 0)
  | i, n+1 =>
    let z := series s w (i+1) n
    (plus (times z.1 w) (coeff s i), plus (times z.2 w) z.1)
def pad (a : Box) := plus a ⟨-10,10⟩
def trig (s : Bool) (a : Jet) : Jet :=
  let z := series s a.v 0 14
  ⟨pad z.1, fun j => times (pad z.2) (a.d j),
    a.ok && decide (-S ≤ a.v.lo ∧ a.v.hi ≤ S)⟩

def input (c : Strip.Cell) := fixed (over ⟨c.1*S,c.2*S⟩ (2^192))
def par := intervals.map input
def radius (j : I) := fixed (over (int (weight j)) 10000)
def atCenter (v : Row) (j : I) := over (int (v j)) denom
def around (v : Row) (j : I) := plus (atCenter v j) ⟨-S,S⟩
def point (p : Record) (j : I) := fixed (atCenter p.c j) * radius j
def ball (p : Record) (j : I) := axis (around p.c j) j * radius j
def middle (i : ℕ) := fixed (over (int (2*(i:ℤ)+1)) 51200)
def slab (i : ℕ) := over ⟨i*S,(i+1)*S⟩ 25600

def run (μ : Jet) (x : I → Jet) := Eval.formula Jet.sqrt trig par μ x
def guards (μ : Jet) (x : I → Jet) : FlipArithmetic.Site → Jet × Jet :=
  let t := μ/x 4
  let X := fun i => x (StripGraph.coord i)
  let B := Eval.b par (x 3)
  let r := Eval.pr par t X B
  let h := Eval.pi par t X B
  let ρ := Eval.radii Jet.sqrt t r h
  let k := Eval.phase par t (x 4) r h ρ
  let a := Eval.outR trig t r h k
  let z := Eval.outI trig t r h k
  let hr := Eval.anchor par.u a
  let hi := Eval.anchor par.u z
  let d := Eval.den Jet.sqrt t hr hi
  fun i => (DD.full t (ρ i),DD.full t d)
def live (a : Jet) := a.ok && decide (0 < a.v.lo)
def safe (μ : Jet) (x : I → Jet) :=
  let g := guards μ x
  live (g 0).1 && live (g 1).1 && live (g 2).1 && live (g 0).2
def within (a : Box) (b : Strip.Cell) :=
  decide (b.1*S ≤ a.lo*scale ∧ a.hi*scale ≤ b.2*S)
def valid (μ : Jet) (x : I → Jet) :=
  safe μ x && decide (∀ j : I, (run μ x j).ok = true)
def valueCheck (i : ℕ) (p : Record) :=
  valid (middle i) (point p) &&
  decide (∀ j : I, within (run (middle i) (point p) j).v (p.mid j) = true)
def slopeCheck (i : ℕ) (p : Record) :=
  valid (axis (slab i) 0) (point p) &&
  decide (∀ j : I, within ((run (axis (slab i) 0) (point p) j).d 0) (p.slope j) = true)
def matrixCheck (i : ℕ) (p : Record) :=
  valid (fixed (slab i)) (ball p) &&
  decide (∀ j k : I, within ((run (fixed (slab i)) (ball p) j).d k) (p.J j k) = true)

def verified (i : ℕ) :=
  let p := record i
  valueCheck i p && slopeCheck i p && matrixCheck i p

end TriOctagon.ABC.Sweep
