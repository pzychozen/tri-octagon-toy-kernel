module

public import TriOctagon.StripLimit
public import TriOctagon.BranchPatches

/-! Exact matrix tests in the normalized coordinates of ABC §§4–6.
Each axis is divided by its own rational patch radius. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip Matrix

abbrev I := Fin 5
abbrev Col := I → Cell
abbrev Row := I → ℤ

def scale : ℤ := 10^18
def denom : ℤ := 3*10^20
def weight (i : I) : ℤ := ![5,5,6,10,1] i
def units (i : I) : ℝ := (weight i:ℝ)/10000
def unscale (x : V) : V := fun i => x i * units i

structure Record where
  c : Row
  A : I → Row
  J : Box
  mid : Col
  slope : Col

def center (p : Record) : V := fun i => (p.c i:ℝ) / denom
def vector (p : Row) : V := fun i => (p i:ℝ) / denom
def defect (p : Record) : Box := fun i j =>
  let b := product (pt p.A) p.J i j
  let z := if i = j then S*scale else 0
  (z-b.2,z-b.1)

def lin (p : Record) (v : Col) (i : I) :=
  magnitude (product (pt p.A) (fun j _ => v j) i 0)

def Pass (p : Record) : Prop := 220*denom ≤ p.c 4 ∧ ∀ i : I,
  1000*Strip.row (defect p) i ≤ 614*(S*scale) ∧
  10000*lin p p.mid i ≤ S*scale ∧
  lin p p.slope i ≤ 9650*(S*scale) ∧
  |p.c i| ≤ 700*denom

def Near (p q : Row) : Prop := ∀ i : I, 100*|p i-q i| ≤ 35*denom
def Refined (p : Record) (v : Row) (r : Col) : Prop :=
  Near p.c v ∧ ∀ i : I, 10^8 * lin p r i ≤ S*scale

instance (p : Record) : Decidable (Pass p) := by unfold Pass; infer_instance
instance (p q : Row) : Decidable (Near p q) := by unfold Near; infer_instance
instance (p : Record) (v : Row) (r : Col) : Decidable (Refined p v r) := by
  unfold Refined; infer_instance

end TriOctagon.ABC
