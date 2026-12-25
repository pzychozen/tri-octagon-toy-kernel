module

public import TriOctagon.FlipArithmetic

/-! M2 formal Taylor calculation modulo t^4, with even real components and
odd imaginary components. The scalar indeterminate t is an amplitude. -/
@[expose] public section
namespace TriOctagon.FlipJet
open FlipArithmetic

abbrev R := Site → E
def sum (x : R) := x 0 + x 1 + x 2
def dot (x y : R) := sum (fun i => x i * y i)
def sq (x : E) := x*x
def cube (x : E) := x*x*x
def u : R := E.coord
def eps := E.rat 1 20
def g := E.rat 1 5
def k (i : Site) := if i = 0 then (1:E) else if i = 1 then
  E.rat 12208964704604097 10000000000000000 else E.rat 635310346037241 100000000000000
def diag (i : Site) := 1 + eps * (k i - sq (u i)) - 3*g
def M (x : R) (i : Site) := diag i * x i + g * sum x
def d (i : Site) := 3*g + eps * (3*sq (u i) - k i)
def JR (x : R) (i : Site) := (1-d i)*x i + g*sum x
def a := (sq (u 0) + sq (u 1)).sqrt
def rad := (dot u u).sqrt
def v₁ (i : Site) := (if i = 0 then u 1 else if i = 1 then -(u 0) else 0) / a
def v₂ (i : Site) := (if i = 0 then u 0*u 2 else if i = 1 then u 1*u 2 else -(sq a)) / (a*rad)
def K₁₁ := dot v₁ (M v₁)
def K₁₂ := dot v₁ (M v₂)
def K₂₂ := dot v₂ (M v₂)
def Δ := (sq (K₁₁-K₂₂) + 4*sq K₁₂).sqrt
def m₁ := (K₁₁+K₂₂+Δ)/2
def m₂ := (K₁₁+K₂₂-Δ)/2
def length := (sq K₁₂ + sq (m₁-K₁₁)).sqrt
def q₁ := K₁₂ / length
def q₂ := (m₁-K₁₁) / length
def η (i : Site) := v₁ i * q₁ + v₂ i * q₂
def critical := (1 + 1/m₁)/9

/-- An odd polynomial p₁ t + p₃ t³ modulo t⁴. -/
structure Odd where
  lin : E
  cub : E

def Odd.add (x y : Odd) : Odd := ⟨x.lin+y.lin,x.cub+y.cub⟩
def Odd.diff (x y : Odd) : Odd := ⟨x.lin-y.lin,x.cub-y.cub⟩
def Odd.scale (x : Odd) (s : E) : Odd := ⟨s*x.lin,s*x.cub⟩
def Odd.sin (x : Odd) : Odd := ⟨x.lin,x.cub-cube x.lin/6⟩
def Odd.atan (x : Odd) : Odd := ⟨x.lin,x.cub-cube x.lin/3⟩
def Odd.cos₂ (x : Odd) := -(sq x.lin)/2
def Odd.divEven (x : Odd) (a b : E) : Odd :=
  ⟨x.lin/a,(x.cub-b*(x.lin/a))/a⟩
def Odd.mulEven (x : Odd) (a b : E) : Odd :=
  ⟨x.lin*a,x.cub*a+x.lin*b⟩

/-- Input u + t²w/2 + i t η. Constant prestage u uses the exact host equation. -/
def re₂ (w : R) (i : Site) := JR (fun j => w j / 2) i - eps * u i * sq (η i)
def im (w : R) (i : Site) : Odd :=
  ⟨M η i, -(eps*(w i*u i*η i + cube (η i)))⟩
def φ (w : R) (i : Site) := ((im w i).divEven (u i) (re₂ w i)).atan
def pair (w : R) (i j : Site) := (((φ w j).diff (φ w i)).scale 3).sin
def angle (w : R) (i : Site) := (φ w i).add
  (((pair w i (i-1)).add (pair w i (i+1))).scale critical)
def radius₂ (w : R) (i : Site) := re₂ w i + sq (im w i).lin/(2*u i)
def real₂ (w : R) (i : Site) := radius₂ w i + u i * (angle w i).cos₂
def imag (w : R) (i : Site) := (angle w i).sin.mulEven (u i) (radius₂ w i)
def gauge (w : R) : Odd :=
  let n : Odd := ⟨dot u (fun i => (imag w i).lin),dot u (fun i => (imag w i).cub)⟩
  (n.divEven (dot u u) (dot u (real₂ w))).atan
def gaugedReal₂ (w : R) (i : Site) :=
  real₂ w i + u i * (gauge w).cos₂ + (imag w i).lin * (gauge w).sin.lin
def gaugedImag (w : R) (i : Site) :=
  ((imag w i).mulEven 1 (gauge w).cos₂).diff
    ((gauge w).sin.mulEven (u i) (real₂ w i))
def projected (w : R) := dot η (fun i => (gaugedImag w i).cub)

def zero : R := fun _ => 0
def B (i : Site) := 2 * gaugedReal₂ zero i
def denom := 1 - g * sum (fun i => 1/d i)
def total := sum (fun i => B i / d i) / denom
def w (i : Site) := (B i + g * total) / d i
def direct := projected zero
def c := projected w
def slaved := c - direct

def side (i j : Site) := u i * η j - u j * η i
def wx := side 2 0 - (side 1 2 + side 0 1)/2
def wy := (3:E).sqrt * (side 0 1 - side 1 2)/2
def gamma := side 1 2 + side 2 0 + side 0 1

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem radial : (∀ i, cert (d i) 9000000000000 10000000000000) ∧
    cert denom 3000000000000 4000000000000 := by decide +kernel

theorem spectrum :
    cert m₁ 4334093508963 4334093508964 ∧ cert m₂ 3331321545361 3331321545362 ∧
    cert q₁ (-234992933107) (-234992933106) ∧ cert q₂ 9997238534785 9997238534786 ∧
    cert critical 3674763946042 3674763946043 := by decide +kernel

theorem coefficient :
    cert direct 2353870304413 2353870304414 ∧
    cert slaved (-1488621807197) (-1488621807196) ∧
    cert c 865248497217 865248497219 := by decide +kernel

theorem readouts : cert wx 31735867316647 31735867316649 ∧
    cert wy 19473470708231 19473470708232 ∧ cert gamma (-433906817335) (-433906817334) := by
  decide +kernel

end TriOctagon.FlipJet
