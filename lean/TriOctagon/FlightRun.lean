module

public import TriOctagon.FlightEndData

/-! This is an arithmetic statement only. No reference orbit is assumed.
The computation starts at the Fourier interval and checks every prestage. -/
@[expose] public section
namespace TriOctagon.Flight

def subset (a b : Box) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
def inside (a b : C) := subset a.1 b.1 && subset a.2 b.2
def finalCheck (x : Row) := inside x.1 finish.1 && inside x.2.1 finish.2.1 &&
  inside x.2.2 finish.2.2

def run : ℕ → Row → Bool
  | 0, x => finalCheck x
  | k+1, x => decide (Accept x) && run k (update x)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 20000000 in
theorem checked : run 300 start = true := by decide +kernel

end TriOctagon.Flight
