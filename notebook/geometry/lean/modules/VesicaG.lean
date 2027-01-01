import Std
/- Vesica, observer translation and Paper G. No external dependencies.
   Denominators cleared. In the axis calculation side length is 2, h²=3.
   The signed areas below are determinants, not half-determinants.
   Times of entry into U+ are checked separately by interval arithmetic. -/
namespace SRG.VesicaG
open Lean.Grind Std
variable {R : Type} [CommRing R]
set_option maxHeartbeats 2000000

def det (a b c d : R) := a*d-b*c
def mass (a b c d e f : R) := a*a+b*b+c*c+d*d+e*e+f*f
def area2 (a b c d e f : R) :=
  det c d e f ^ 2 + det e f a b ^ 2 + det a b c d ^ 2
-- For z = (a+ib,c+id,e+if), the normalized statistic is area2/(3*mass²).
theorem gram (a b c d e f : R) :
    mass a b c d e f ^ 2 - 4 * area2 a b c d e f =
    (a*a-b*b+c*c-d*d+e*e-f*f)^2 + (2*(a*b+c*d+e*f))^2 := by
  unfold area2 det mass
  grind

-- A common translation leaves Gamma fixed.
theorem signed_sum (a b c d e f x y : R) :
    det (c-x) (d-y) (e-x) (f-y) + det (e-x) (f-y) (a-x) (b-y)
    + det (a-x) (b-y) (c-x) (d-y) = det c d e f + det e f a b + det a b c d := by
  unfold det
  grind

theorem barycentric (a b c d e f : R) :
    a * det c d e f + c * det e f a b + e * det a b c d = 0 ∧
    b * det c d e f + d * det e f a b + f * det a b c d = 0 := by
  unfold det
  constructor <;> grind

-- The centered vertices have sum zero. Translate by (x,y) from the centroid.
theorem second_moment (a b c d e f x y : R) (hx : a+c+e=0) (hy : b+d+f=0) :
    (a-x)^2-(b-y)^2+(c-x)^2-(d-y)^2+(e-x)^2-(f-y)^2 =
      a*a-b*b+c*c-d*d+e*e-f*f+3*(x*x-y*y) ∧
    2*((a-x)*(b-y)+(c-x)*(d-y)+(e-x)*(f-y)) =
      2*(a*b+c*d+e*f)+6*x*y ∧
    mass (a-x) (b-y) (c-x) (d-y) (e-x) (f-y) =
      mass a b c d e f+3*(x*x+y*y) := by
  unfold mass
  refine ⟨?_,?_,?_⟩ <;> grind

-- Horizontal endpoints (-1,-r),(1,-r), upper apex (0,2r), r=h/3.
-- r²=1/3. After translation by (x,y), I=4+3(x²+y²).
theorem radial (r x y : R) (hr : 3*r*r=1) :
    mass (-1-x) (-r-y) (-x) (2*r-y) (1-x) (-r-y) = 4+3*(x*x+y*y) ∧
    area2 (-1-x) (-r-y) (-x) (2*r-y) (1-x) (-r-y) = 4+6*(x*x+y*y) := by
  unfold mass area2 det
  constructor <;> grind

theorem radial_gap (s : R) :
    (4+3*s)^2 - 4*(4+6*s) = 9*s*s := by grind

-- t = 0 at C+, t = 1 at the center O. The first and third areas agree.
theorem axis (r t : R) (hr : 3*r*r=1) :
    det 0 ((2+t)*r) 1 ((t-1)*r) = -(2+t)*r ∧
    det 1 ((t-1)*r) (-1) ((t-1)*r) = 2*(t-1)*r ∧
    det (-1) ((t-1)*r) 0 ((2+t)*r) = -(2+t)*r ∧
    mass (-1) ((t-1)*r) 0 ((2+t)*r) 1 ((t-1)*r) = 4+t*t ∧
    area2 (-1) ((t-1)*r) 0 ((2+t)*r) 1 ((t-1)*r) = 4+2*t*t := by
  unfold mass area2 det
  refine ⟨?_,?_,?_,?_,?_⟩ <;> grind

theorem observe (r t : R) :
    2*(-(2+t)*r)+2*(t-1)*r = -6*r ∧
    2*(t-1)*r-(-(2+t)*r)=3*t*r := by constructor <;> grind

-- At C+, area per pair / I is -r/2, exactly the negative of the height ratio.
theorem center (r : R) (hr : 3*r*r=1) :
    2*(-2*r) = (-r)*4 ∧ 12*(r*r)=2^2 ∧
    12*(4:R)=3*4^2 := by refine ⟨?_,?_,?_⟩ <;> grind

theorem midpoint :
    25*(6:Int)=2*(3*5^2) ∧ 12*(6:Int)<3*5^2 := by decide

theorem deficit (t : R) :
    (4+t*t)^2-4*(4+2*t*t)=t^4 := by grind

-- For arbitrary semi-base x and altitude h take vertices (-x,0),(0,h),(x,0).
theorem isosceles_O (x h : R) :
    mass (-x) 0 0 h x 0 ^ 2-4*area2 (-x) 0 0 h x 0 = (h*h-2*x*x)^2 := by
  unfold mass area2 det
  grind

theorem isosceles_C (x r : R) :
    mass (-x) (-r) 0 (2*r) x (-r) ^ 2-4*area2 (-x) (-r) 0 (2*r) x (-r) =
      4*(x*x-3*r*r)^2 := by
  unfold mass area2 det
  grind

-- u,v,w are the squared factors of the first Fourier step.
theorem first_deficit (u v w : R) :
    2*((u+v+w)^2-3*(u*v+v*w+w*u)) = (u-v)^2+(v-w)^2+(w-u)^2 := by grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem only_center (t : R) :
    (4+t*t)^2 = 4*(4+2*t*t) ↔ t=0 := by
  constructor
  · intro e
    have ht : t^4=0 := by grind
    by_cases h : t<0
    · have a := OrderedRing.mul_pos (a := -t) (b := -t) (by grind) (by grind)
      have b := OrderedRing.mul_pos a a
      grind
    by_cases k : 0<t
    · have a := OrderedRing.mul_pos k k
      have b := OrderedRing.mul_pos a a
      grind
    grind
  · intro e
    grind
end SRG.VesicaG

namespace SRG.VesicaG
open Lean.Grind Std
variable {R : Type} [CommRing R]
-- z=(a,b*omega,c*conj(omega)), omega=-1/2-i sqrt(3)/2.
-- m = mean(z), D = sum(z_j^2) - 3*m^2. The assumptions encode
-- 6*Re m, 6*Im m and twice Im(sum(z_j^2)). Consequently
-- 3*Im D = sqrt(3)*(b-c)*(a+b+c).
theorem split (a b c s mx my u : R)
    (realpart : 6*mx=2*a-b-c) (imagpart : 6*my=s*(c-b))
    (uncentered : 2*u=s*(b*b-c*c)) :
    6*(u-6*mx*my) = 2*s*(b-c)*(a+b+c) := by grind

-- Distinguish the two shape tests. R0 is the common circle radius and
-- x is half the center spacing. For the centroid let h=3*r.
theorem spacing (x h r R0 : R) (circle : x*x+h*h=R0*R0) (height : h=3*r) :
    h*h-2*x*x = R0*R0-3*x*x ∧
    3*(x*x-3*r*r) = (2*x)^2-R0*R0 := by constructor <;> grind

-- Remove the common shift by applying -L/3. Multiply through by 3.
theorem center_by_L (a b c p : R) (e : a+b+c=0) :
    2*(a-p)-(b-p)-(c-p) = 3*a ∧
    2*(b-p)-(a-p)-(c-p) = 3*b ∧
    2*(c-p)-(a-p)-(b-p) = 3*c := by
  refine ⟨?_,?_,?_⟩ <;> grind
end SRG.VesicaG
