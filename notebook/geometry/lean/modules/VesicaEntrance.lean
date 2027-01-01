import VesicaFlight
namespace TriOctagon.VesicaEntrance
open Flight Alternating
open VesicaFlight (decimal launch launchBox starts)

def goal (b : Bool) : Row :=
  if b then
    ((decimal (-8546903661), decimal (-12416873492)),
     (decimal (-8530216802), decimal (-12650035635)),
     (decimal (-15870613792), decimal (-12710932619)))
  else
    ((decimal (-9917242059), decimal 11352391498),
     (decimal (-10147287012), decimal 11393890649),
     (decimal (-8390848434), decimal 18521288058))

def encloses (b : Bool) (x : Row) :=
  inside x.1 (goal b).1 && inside x.2.1 (goal b).2.1 && inside x.2.2 (goal b).2.2

def verify (b : Bool) : ℕ → Row → Bool
  | 0, x => encloses b x
  | k+1, x => decide (Accept x) && verify b k (update x)

set_option maxRecDepth 90000
set_option maxHeartbeats 22000000

theorem fourier_flight : verify false 197 start = true := by decide +kernel
theorem midpoint_flight : verify true 198 launchBox = true := by decide +kernel

variable {x : Tri} {a : Row} {u : BranchChart.U} {m μ : ℝ}
theorem propagate (hl : In lambda (paper u m μ).l) (b : Bool) (n : ℕ) (h : Covers a x)
    (e : verify b n a = true) : Covers (goal b) ((F (paper u m μ))^[n] x) := by
  induction n generalizing a x with
  | zero =>
    simp only [verify,encloses,Bool.and_eq_true] at e
    exact ⟨include_cell h.1 e.1.1,include_cell h.2.1 e.1.2,include_cell h.2.2 e.2⟩
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Function.iterate_succ_apply]
    exact ih (one h hl e.1) e.2

end TriOctagon.VesicaEntrance
