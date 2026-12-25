module

public import TriOctagon.FlightBox

/-! Computable checks for a simultaneous update. The three sites use
the same prestage. The rounded sine uses the integer midpoint of the kick. -/
@[expose] public section
namespace TriOctagon.Flight

def size : ℕ := 2^1408
def den (k : ℕ) := (2*k+2)*(2*k+3)

def horner (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => size
  | n+1, k => size - a * horner a n (k+1) / (size*size*den k)

def expansion (x : ℤ) := horner (x.natAbs^2) 112 0

def mid (x : Box) := (x.lo+x.hi)/2

def sine (x : Box) : Box :=
  let t := mid x * (expansion (mid x) : ℤ) / S
  let e := x.hi - mid x + 114
  ⟨t-e,t+e⟩

def cosSq (x : Box) := minus (int 1) (sq (sine x))
def cosine (x : Box) := root (cosSq x)
abbrev valid (x : Box) := -S ≤ x.lo ∧ x.hi ≤ S ∧ 0 ≤ (cosSq x).lo

abbrev C := Box × Box
abbrev Row := C × C × C

def add (a b : C) : C := (plus a.1 b.1,plus a.2 b.2)
def scale (c : Box) (a : C) : C := (times c a.1,times c a.2)
def divide (a : C) (n : ℤ) : C := (over a.1 n,over a.2 n)
def norm2 (a : C) := plus (sq a.1) (sq a.2)
def magnitude (a : C) := root (norm2 a)
def stage (k : Box) (a b c : C) :=
  add (scale (plus (over (int 3) 5) (over (minus k (norm2 a)) 20)) a)
    (divide (add b c) 5)

def k0 := int 1
def k1 := over (int 12208964704604097) 10000000000000000
def k2 := over (int 635310346037241) 100000000000000

def pre (x : Row) : Row :=
  (stage k0 x.1 x.2.2 x.2.1, stage k1 x.2.1 x.1 x.2.2, stage k2 x.2.2 x.2.1 x.1)
def wedge (a b : C) :=
  times (minus (times b.2 a.1) (times b.1 a.2)) (invert (times (magnitude a) (magnitude b)))
def triple (t : Box) := minus (times (int 3) t) (times (int 4) (cube t))
def pair (a b : C) := triple (wedge a b)
def parameter : ℤ := 2638351469025341116410184635357387036245082932984107371028809955892854326694300347199738117673522298854481779110637711104050290312114634695775823572787155869005421226196651580634541814351379561621678050667897900648618873361489946478176766676639768450300586318605193394683439734802340786930375266316291938143128600431230164832156500475826945990037210426073090821628384964073458322773906666981015143576403823558817791446494045
def lambda : Box := ⟨parameter,parameter+1⟩
def kick (a b c : C) := times lambda (plus (pair a b) (pair a c))
def turn (a : C) (t : Box) : C :=
  (minus (times a.1 (cosine t)) (times a.2 (sine t)),
   plus (times a.1 (sine t)) (times a.2 (cosine t)))

abbrev ready (a b c : C) := 0 < (norm2 a).lo ∧ 0 < (norm2 b).lo ∧ 0 < (norm2 c).lo ∧
    0 < (times (magnitude a) (magnitude b)).lo ∧
    0 < (times (magnitude a) (magnitude c)).lo ∧ valid (kick a b c)

abbrev Accept (x : Row) := let y := pre x
  ready y.1 y.2.2 y.2.1 ∧ ready y.2.1 y.1 y.2.2 ∧ ready y.2.2 y.2.1 y.1

def update (x : Row) : Row :=
  let y := pre x
  (turn y.1 (kick y.1 y.2.2 y.2.1), turn y.2.1 (kick y.2.1 y.1 y.2.2),
   turn y.2.2 (kick y.2.2 y.2.1 y.1))

def start : Row :=
  ((int 1,int 0), (over (int (-1)) 2,minus (int 0) (over (root (int 3)) 2)),
    (over (int (-1)) 2,over (root (int 3)) 2))

end TriOctagon.Flight
