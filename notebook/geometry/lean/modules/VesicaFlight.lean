import TriOctagon.FlightTheorem

/-! The midpoint launch. End boxes are widened integer proposals only:
the full flight and its inclusion in those boxes reduce in the kernel. -/
namespace TriOctagon.VesicaFlight
open Flight Alternating

noncomputable def launch : Tri := fun i =>
  if i = 0 then ⟨Real.sqrt (9/5)/2,-(Real.sqrt (3/5)/2)⟩
  else if i = 1 then ⟨-(Real.sqrt (9/5)/2),-(3*(Real.sqrt (3/5)/2))⟩
  else ⟨-(Real.sqrt (9/5)/2),Real.sqrt (3/5)/2⟩

def A := over (root (over (int 9) 5)) 2
def B := over (root (over (int 3) 5)) 2
def launchBox : Row := ((A,neg B),(neg A,neg (times (int 3) B)),(neg A,B))

theorem starts : Covers launchBox launch := by
  have h₂ : (2:ZMod 3) ≠ 0 := by decide
  have h₃ : (2:ZMod 3) ≠ 1 := by decide
  have h₀ : In (int 0) 0 := by simpa using exactInt 0
  have ha : In (root (over (int 9) 5)) (Real.sqrt (9/5)) := by
    exact radical (by simpa using (exactInt 9).div (show (0:ℤ)<5 by decide)) (by decide +kernel)
  have hb : In (root (over (int 3) 5)) (Real.sqrt (3/5)) := by
    exact radical (by simpa using (exactInt 3).div (show (0:ℤ)<5 by decide)) (by decide +kernel)
  have aa : In A (Real.sqrt (9/5)/2) := by simpa [A] using ha.div (show (0:ℤ)<2 by decide)
  have bb : In B (Real.sqrt (3/5)/2) := by simpa [B] using hb.div (show (0:ℤ)<2 by decide)
  have n {b : Box} {z : ℝ} (h : In b z) : In (neg b) (-z) := by
    simpa [neg] using h₀.sub h
  simp only [Covers,Contains,launch,launchBox,h₂,h₃,one_ne_zero,ite_false,ite_true]
  exact ⟨⟨aa,n bb⟩,⟨n aa,n (by simpa using (exactInt 3).mul bb)⟩,n aa,bb⟩

def decimal (n : ℤ) : Box := ⟨(n-1)*S/10^10,(n+1)*S/10^10+1⟩

def landing : Row :=
  ((decimal (-8547358955), decimal (-12416872984)),
   (decimal (-8530705852), decimal (-12650020593)),
   (decimal (-15870282376), decimal (-12711802592)))

def encloses (x : Row) :=
  inside x.1 landing.1 && inside x.2.1 landing.2.1 && inside x.2.2 landing.2.2

def verify : ℕ → Row → Bool
  | 0, x => encloses x
  | k+1, x => decide (Accept x) && verify k (update x)

set_option maxRecDepth 90000 in
set_option maxHeartbeats 22000000 in
theorem flight : verify 300 launchBox = true := by decide +kernel

variable {x : Tri} {a : Row} {u : BranchChart.U} {m μ : ℝ}
theorem propagate (hl : In lambda (paper u m μ).l) (n : ℕ) (h : Covers a x)
    (e : verify n a = true) : Covers landing ((F (paper u m μ))^[n] x) := by
  induction n generalizing a x with
  | zero =>
    simp only [verify,encloses,Bool.and_eq_true] at e
    exact ⟨include_cell h.1 e.1.1,include_cell h.2.1 e.1.2,include_cell h.2.2 e.2⟩
  | succ n ih =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Function.iterate_succ_apply]
    exact ih (one h hl e.1) e.2

end TriOctagon.VesicaFlight
