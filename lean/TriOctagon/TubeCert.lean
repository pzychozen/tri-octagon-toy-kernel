module

public import TriOctagon.TubeMap
public import TriOctagon.ReturnClock

/-! Three outward-rounded passes through the exact 800-frame map. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes StripJet

def span (l h : ℤ) : Box := ⟨l*10^16,h*10^16⟩
def seed (c v : Box) : State := (axis c 0,axis v 1)
def baseC := span 36602540378434 36602540378436
def baseV := span 12162981336931 12162981336932
def wideC := span 36502540378434 36702540378436
def wideV := span 2162981336931 22162981336932

def within (a b : Box) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
def encloses (c v : Box) (u : State) : Bool := within u.1.v c && within u.2.v v
def near := encloses (span 36602540377435 36602540379435) (span 12162981335931 12162981337932)
def band (m : ℤ) : Box := ⟨-m,m⟩
def slope (u : State) : Bool :=
  within (u.1.d 0) (band (10^21)) && within (u.1.d 1) (band (10^21)) &&
  within (u.2.d 0) (band (8*10^27)) && within (u.2.d 1) (band (95*10^28))

def arrivals := encloses (span 36600000000000 36610000000000) (span 3000000000000 21000000000000)
def launchC : Box := ⟨380530127 * 10^21,380587787 * 10^21⟩
def launchV : Box := ⟨56676983 * 10^21,59687983 * 10^21⟩

def rebox (v d e : Box) : Jet := ⟨v,fun i => if i = 0 then d else e,true⟩
def packet (p a b q c d : Box) : State := (rebox p a b,rebox q c d)
def handoff (full : Bool) (w u : State) : Bool :=
  w.1.ok && w.2.ok && encloses w.1.v w.2.v u &&
    (!full || (within (u.1.d 0) (w.1.d 0) && within (u.1.d 1) (w.1.d 1) &&
      within (u.2.d 0) (w.2.d 0) && within (u.2.d 1) (w.2.d 1)))

inductive Pass (full : Bool) (test : State → Bool) : ℕ → ℕ → State → Prop where
  | last {l t u} (h : steps ReturnClock.k l t u test = true) : Pass full test l t u
  | link {l t u w n} (h : steps ReturnClock.k l t u (handoff full w) = true)
      (tail : Pass full test n (t+l) (if full then w else seed w.1.v w.2.v)) : Pass full test (l+n) t u

end TriOctagon.Tube
