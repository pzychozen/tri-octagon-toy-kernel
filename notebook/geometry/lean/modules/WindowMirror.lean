import VesicaFirst

/-! Conjugation exchanges the two complete first-visit tests,
including the live-anchor checks. Time starts at the launch. -/
noncomputable section
namespace TriOctagon.WindowMirror
open Alternating
open Readouts (mirror)
open VesicaPair (Recognized)
open VesicaFirst (First Misses)
open StripEndpoint (Up)
open Strip (reflect)
open FlipArithmetic (Host)
open FlipJet (Mu)
open ABC (model)
open Endpoint (stop)

theorem commute (p : Model) (x : Tri) (k : ℕ) :
    (F p)^[k] (mirror x) = mirror ((F p)^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,F_mirror,Function.iterate_succ_apply']

theorem projection (p : Model) (x : Tri) :
    BranchChart.proj p.u (gauge p (mirror x)) =
      reflect (BranchChart.proj p.u (gauge p x)) := by
  rw [gauge_mirror]
  funext i
  fin_cases i <;> norm_num [BranchChart.reflect_coord,BranchChart.proj,mirror,BranchChart.dot]
    <;> ring

def Down (p : Model) (x : Tri) : Prop :=
  Up (reflect (BranchChart.proj p.u (gauge p x)))

def FirstDown (p : Model) (k : ℕ) (x : Tri) : Prop :=
  (anchor p ((F p)^[k] x) ≠ 0 ∧ Down p ((F p)^[k] x)) ∧
  ∀ j < k, anchor p ((F p)^[j] x) ≠ 0 ∧ ¬Down p ((F p)^[j] x)

theorem first_down (p : Model) (x : Tri) (k : ℕ) :
    FirstDown p k x ↔ First p k (mirror x) := by
  simp [FirstDown,Down,First,Recognized,Misses,commute,anchor_mirror,projection]

theorem first_up (p : Model) (x : Tri) (k : ℕ) :
    FirstDown p k (mirror x) ↔ First p k x := by
  rw [first_down,show mirror (mirror x) = x by funext i; simp [mirror]]

theorem launches {u : BranchChart.U} {μ : ℝ}
    (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ) :
    FirstDown (model u μ) 197 (mirror Magnetic.input) ∧
    FirstDown (model u μ) 198 (mirror VesicaFlight.launch) := by
  rw [first_up,first_up]
  exact VesicaFirst.first hu fx h

#print axioms launches
end TriOctagon.WindowMirror
