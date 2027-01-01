import Std

/- SRG on the three squared sides of a noncollapsed triangle.
Translate the first vertex to zero. The other vertices are x+iy and z+iw.
U is the sum of the three complex squared edge vectors, with no conjugation.
If p = g ± (r+is) maximizes the area score then 9(r+is)^2 = -U by the
centred second moment formula. Only this last premise is required below.
The result uses the unnormalised G with diagonal -2 and off-diagonal +1. -/
namespace SRGGap
open Lean.Grind Std
variable {R : Type} [CommRing R]
def ga (a b c : R) := -2*a+b+c
def energy (a b c : R) := ga a b c ^ 2 + ga b c a ^ 2 + ga c a b ^ 2
def sq (x y : R) := x^2+y^2
def u (x y z w : R) := x^2-y^2+z^2-w^2+(x-z)^2-(y-w)^2
def v (x y z w : R) := 2*(x*y+z*w+(x-z)*(y-w))
theorem diff (a b c : R) : ga b c a - ga c a b = 3*(c-b) := by unfold ga; grind
theorem equal_mean (a b c : R) : ga a b c = 0 ↔ 2*a = b+c := by unfold ga; grind
theorem variance (a b c : R) :
   energy a b c = 3*((a-b)^2+(b-c)^2+(c-a)^2) := by unfold energy ga; grind
theorem moment (x y z w : R) :
   3*sq (u x y z w) (v x y z w) =
    2 * energy (sq (x-z) (y-w)) (sq z w) (sq x y) := by
  unfold u v energy ga sq
  grind
theorem gap (x y z w r s : R)
    (hx : 9*(r^2-s^2) = -u x y z w) (hy : 18*r*s = -v x y z w) :
    243 * (sq (2*r) (2*s))^2 =
    32 * energy (sq (x-z) (y-w)) (sq z w) (sq x y) := by
  have h := moment x y z w
  have h1 : u x y z w = -(9*(r^2-s^2)) := by grind
  have h2 : v x y z w = -(18*r*s) := by grind
  rw [h1,h2] at h
  calc
    _ = 16*(3*sq (-(9*(r^2-s^2))) (-(18*r*s))) := by unfold sq; grind
    _ = _ := by rw [h]; grind
#print axioms gap
end SRGGap
