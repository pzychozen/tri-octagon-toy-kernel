import TriOctagon.CriticalProjection
import VesicaFlight

/-! Each earlier state fails the fifth strict membership test. -/
namespace TriOctagon.VesicaMiss
open Flight
open Alternating (Tri Model anchor gauge)
open FlipArithmetic (Host)
open FlipJet (Mu)
open CriticalProjection (Site host col dot checked dot_bound)
open StripEndpoint (U)
open scoped ComplexConjugate

def sample (side : Row) (i : Site) : C := if i = 0 then side.1 else if i = 1 then side.2.1 else side.2.2
def rx (side : Row) (i : Site) := ((sample side) i).1
def ix (side : Row) (i : Site) := ((sample side) i).2
def ar (side : Row) := dot host (rx side)
def ai (side : Row) := dot host (ix side)
def normSq (side : Row) := plus (sq (ar side)) (sq (ai side))
def den (side : Row) := root (normSq side)
def imag (side : Row) (i : Site) :=
  times (minus (times ((ix side) i) (ar side)) (times ((rx side) i) (ai side))) (invert (den side))
def last (a : Row) : Box := dot (col true) (imag a)
def outside (a : Row) : Bool := decide
  (0 ≤ (normSq a).lo ∧ 0 < (den a).lo ∧
    ((last a).hi * 2^306 ≤ (U 4).1 * S ∨ (U 4).2 * S ≤ (last a).lo * 2^306))

def excluded : ℕ → Row → Bool
  | 0, _ => true
  | k+1, a => outside a && decide (Accept a) && excluded k (update a)

set_option maxRecDepth 90000
set_option maxHeartbeats 40000000

theorem fourier_history : excluded 197 start = true := by decide +kernel
theorem midpoint_history : excluded 198 VesicaFlight.launchBox = true := by decide +kernel

end TriOctagon.VesicaMiss
