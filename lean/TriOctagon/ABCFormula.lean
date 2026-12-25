module

public import TriOctagon.ABCInputs

/-! Straight-line evaluation of the divided quotient. A pair represents c+t*d
exactly. No small nonzero subtraction or division by t is required. -/
@[expose] public section
namespace TriOctagon.ABC
open FlipArithmetic

structure DD (α : Type) where
  c : α
  d : α

namespace DD
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α]
def full (t : α) (x : DD α) := x.c + t * x.d
def plus (x y : DD α) : DD α := ⟨x.c+y.c,x.d+y.d⟩
def sub (x y : DD α) : DD α := ⟨x.c-y.c,x.d-y.d⟩
def mul (t : α) (x y : DD α) : DD α :=
  ⟨x.c*y.c,x.d*y.c+x.c*y.d+t*x.d*y.d⟩
def div (t : α) (x y : DD α) : DD α :=
  ⟨x.c/y.c,(x.d*y.c-x.c*y.d)/(y.c*full t y)⟩
def root (sqrt : α → α) (t : α) (x : DD α) : DD α :=
  ⟨sqrt x.c,x.d/(sqrt x.c+sqrt (full t x))⟩
def scale (a : α) (x : DD α) : DD α := ⟨a*x.c,a*x.d⟩
end DD

namespace Eval
open DD
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Zero α] [One α]
abbrev Vec (α : Type) := Site → α
abbrev Pair (α : Type) := Site → DD α
def dot (x y : Vec α) := x 0*y 0+x 1*y 1+x 2*y 2
def T (α : Type) [Zero α] [One α] : DD α := ⟨0,1⟩
def b (p : Params α) (y : α) : Pair α := fun i => ⟨p.ve i,y*p.vp i⟩
def pr (p : Params α) (t : α) (X : Vec α) (B : Pair α) : Pair α := fun i =>
  let f := full t (B i)
  let x := X i
  ⟨p.u i, dot (p.JR i) X - p.ep *
    ((1+1+1)*p.u i*t*(x*x)+p.u i*(f*f)+(t*t)*(x*x*x)+t*x*(f*f))⟩
def pi (p : Params α) (t : α) (X : Vec α) (B : Pair α) : Pair α := fun i =>
  let x := X i
  let z := B i
  let m := plus (plus (DD.scale (p.M i 0) (B 0)) (DD.scale (p.M i 1) (B 1))) (DD.scale (p.M i 2) (B 2))
  let l := mul t (DD.scale x (DD.scale ((1+1)*p.u i) (T α))) z
  let h := mul t (DD.scale (x*x) (mul t (T α) (T α))) z
  sub m (DD.scale p.ep (plus (plus l h) (mul t (T α) (mul t (mul t z z) z))))
def radii (sqrt : α → α) (t : α) (r j : Pair α) : Pair α := fun i =>
  root sqrt t (plus (mul t (r i) (r i)) (mul t (T α) (mul t (j i) (j i))))
def cube (t : α) (x : DD α) := mul t (mul t x x) x
def term (t : α) (r h ρ : Pair α) (i j : Site) : DD α :=
  let a := plus (mul t (r j) (r i)) (mul t (mul t (T α) (h j)) (h i))
  let z := sub (mul t (h j) (r i)) (mul t (r j) (h i))
  div t (sub (mul t (DD.scale (1+1+1) (mul t a a)) z) (mul t (T α) (cube t z)))
    (mul t (cube t (ρ j)) (cube t (ρ i)))
def phase (p : Params α) (t n : α) (r h ρ : Pair α) : Pair α := fun i =>
  mul t ⟨p.lc,n⟩ (plus (term t r h ρ i (i+1)) (term t r h ρ i (i+2)))
def trig (tail : Bool → α → α) (s : Bool) (t : α) (d : DD α) : DD α :=
  let k := full t d * full t d
  ⟨1,k * tail s (t*k)⟩
def outR (tail : Bool → α → α) (t : α) (r h phase : Pair α) : Pair α := fun i =>
  let co := trig tail false t (phase i)
  let si := mul t (phase i) (trig tail true t (phase i))
  sub (mul t (r i) co) (mul t (mul t (T α) (h i)) si)
def outI (tail : Bool → α → α) (t : α) (r h phase : Pair α) : Pair α := fun i =>
  let co := trig tail false t (phase i)
  let si := mul t (phase i) (trig tail true t (phase i))
  plus (mul t (r i) si) (mul t (h i) co)
def anchor (u : Vec α) (r : Pair α) : DD α :=
  plus (plus (DD.scale (u 0) (r 0)) (DD.scale (u 1) (r 1))) (DD.scale (u 2) (r 2))
def den (sqrt : α → α) (t : α) (r h : DD α) :=
  root sqrt t (plus (mul t r r) (mul t (T α) (mul t h h)))
def qr (t : α) (r h : Pair α) (hr hi d : DD α) : Pair α := fun i =>
  div t (plus (mul t (r i) hr) (mul t (mul t (T α) (h i)) hi)) d
def qi (t : α) (r h : Pair α) (hr hi d : DD α) : Pair α := fun i =>
  div t (sub (mul t (h i) hr) (mul t (r i) hi)) d
def result (p : Params α) (X : Vec α) (y : α) (R H : Pair α) : I → α :=
  let im := fun k => dot (p.V k) (fun j => (H j).d) + y*p.perp k
  ![(R 0).d-X 0,(R 1).d-X 1,(R 2).d-X 2,im false,im true]
def formula (sqrt : α → α) (tail : Bool → α → α) (p : Params α) (μ : α) (x : I → α) : I → α :=
  let t := μ/x 4
  let X := fun i => x (StripGraph.coord i)
  let B := b p (x 3)
  let r := pr p t X B
  let h := pi p t X B
  let ρ := radii sqrt t r h
  let k := phase p t (x 4) r h ρ
  let a := outR tail t r h k
  let z := outI tail t r h k
  let hr := anchor p.u a
  let hi := anchor p.u z
  let d := den sqrt t hr hi
  result p X (x 3) (qr t a z hr hi d) (qi t a z hr hi d)
end Eval
end TriOctagon.ABC
