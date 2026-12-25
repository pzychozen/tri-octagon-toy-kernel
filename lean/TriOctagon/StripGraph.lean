module

public import TriOctagon.StripJet

/-! Fixed-point arithmetic for the full rectangle containing the last strip.
This file has no analytic inputs. StripGraphProof connects it to the native quotient. -/
@[expose] public section
namespace TriOctagon.StripGraph
open Boxes ZInterval StripJet
abbrev Site := ZMod 3
def billion (a b : ℤ) : Box := ⟨a*10^21,b*10^21⟩
def tenth (m : ℤ) : Box := ⟨m*10^29,m*10^29⟩
def tight (c : ℤ) : Box := ⟨c*10^15,(c+1)*10^15⟩
def host (i : Site) : Box :=
  if i = 0 then tight 1554467816928818
  else if i = 1 then tight 1573421131869043
  else tight 2085939972794636
def well (i : Site) : Box :=
  if i = 0 then int 1 else if i = 1 then billion 1220896470 1220896471
  else billion 6353103460 6353103461
def center : Fin 5 → ℤ :=
  ![-60842674718,-63673785345,-77607505831,-10149251548,437234274669]
def chart (i : Fin 5) : Box :=
  ⟨(center i - 35000000)*10^18,(center i + 35000000)*10^18⟩
def a := root (plus (sq (host 0)) (sq (host 1)))
def r := root (plus (plus (sq (host 0)) (sq (host 1))) (sq (host 2)))
def B (b : Bool) (i : Site) : Box :=
  if b then
    times (if i = 0 then times (host 0) (host 2)
      else if i = 1 then times (host 1) (host 2) else neg (sq a)) (invert (times a r))
  else times (if i = 0 then host 1 else if i = 1 then neg (host 0) else int 0) (invert a)

def lam := billion 372475394 372476395
def onsite := billion 50000000 50000000
def coord (i : Site) : Fin 5 := if i = 0 then 0 else if i = 1 then 1 else 2
structure Region where
  X : Fin 5 → Box
  L : Box

def full : Region := ⟨chart,lam⟩

variable (w : Region)
def xr (i : Site) := fixed (host i) + axis (w.X (coord i)) (coord i)
def xi (i : Site) := fixed (B false i) * axis (w.X 3) 3 + fixed (B true i) * axis (w.X 4) 4
def factor (i : Site) := fixed (tenth 6) +
  fixed onsite * (fixed (well i) - (xr w i * xr w i + xi w i * xi w i))
def pre (x : Site → Jet) (i : Site) :=
  factor w i * x i + fixed (tenth 2) * (x (i-1) + x (i+1))
def pr := pre w (xr w)
def pi := pre w (xi w)
def rad (i : Site) := (pr w i * pr w i + pi w i * pi w i).sqrt
def wedge (i j : Site) :=
  (pi w j * pr w i - pr w j * pi w i) * (rad w i * rad w j).inv
def term (i j : Site) :=
  let t := wedge w i j
  fixed (int 3) * t - fixed (int 4) * (t * t * t)
def delta (i : Site) := fixed w.L * (term w i (i-1) + term w i (i+1))
def fr (i : Site) := pr w i * (delta w i).cos - pi w i * (delta w i).sin
def fi (i : Site) := pr w i * (delta w i).sin + pi w i * (delta w i).cos
def inner (b : Site → Box) (x : Site → Jet) :=
  fixed (b 0) * x 0 + fixed (b 1) * x 1 + fixed (b 2) * x 2
def hr := inner host (fr w)
def hi := inner host (fi w)
def scale := (hr w * hr w + hi w * hi w).sqrt.inv
def qr (i : Site) := (fr w i * hr w + fi w i * hi w) * scale w
def qi (i : Site) := (fi w i * hr w - fr w i * hi w) * scale w
def jac : Fin 5 → Jet := ![qr w 0 - fixed (host 0),qr w 1 - fixed (host 1),
  qr w 2 - fixed (host 2),inner (B false) (qi w),inner (B true) (qi w)]

def within (x : Box) (t : Strip.Cell) :=
  t.1 * S ≤ x.lo * Strip.T ∧ x.hi * Strip.T ≤ t.2 * S

instance (x : Box) (t : Strip.Cell) : Decidable (within x t) := by unfold within; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem nonsingular :
    (∀ i : Site, (rad full i).ok = true ∧ 0 < (rad full i).v.lo) ∧ (scale full).ok = true := by
  decide +kernel

theorem checked :
    ∀ i : Fin 5, (jac full i).ok = true ∧ ∀ j, within ((jac full i).d j) (Strip.D i j) := by
  decide +kernel

end TriOctagon.StripGraph
