import WindowBounds
import WindowMirror

/-! A counterexample to one-tick arrival spacing for mirror-related windows.
All six source components are exact rationals with denominator one million. -/
noncomputable section
namespace TriOctagon.WindowExample
open Flight
open Alternating (Tri Model F)
open Readouts (mirror)
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open WindowMirror (FirstDown)
open VesicaFirst (First)
open Endpoint (stop)
open ABC (model)

def value (x y : ℤ) : ℂ := ⟨(x:ℝ)/1000000, (y:ℝ)/1000000⟩
def witness : Tri := fun i =>
  if i=0 then value 1493585 203584
  else if i=1 then value 1509777 220493
  else value 2008284 (-318031)

def cell (x : ℤ) := over (int x) 1000000
def row : Row := ((cell 1493585,cell 203584),(cell 1509777,cell 220493),
    (cell 2008284,cell (-318031)))
def reflected : Row := ((row.1.1,neg row.1.2),(row.2.1.1,neg row.2.1.2),
    (row.2.2.1,neg row.2.2.2))

theorem bound (x : ℤ) : In (cell x) ((x:ℝ)/1000000) := by
  simpa [cell] using (exactInt x).div (show (0:ℤ)<1000000 by decide)

theorem enclosed : Covers row witness := by
  have h₂ : (2:ZMod 3) ≠ 0 := by decide
  have h₃ : (2:ZMod 3) ≠ 1 := by decide
  simp only [Covers,Contains,witness,value,row,h₂,h₃,one_ne_zero,ite_false,ite_true]
  exact ⟨⟨bound _,bound _⟩,⟨bound _,bound _⟩,bound _,bound _⟩

theorem conjugated : Covers reflected (mirror witness) := by
  have zero : In (int 0) 0 := by simpa using exactInt 0
  have negated {a : C} {z : ℂ} (h : Contains a z) :
      Contains (a.1,neg a.2) (starRingEnd ℂ z) :=
    ⟨by simpa using h.1,by simpa [neg] using zero.sub h.2⟩
  exact ⟨negated enclosed.1,negated enclosed.2.1,negated enclosed.2.2⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem immediate : WindowBounds.test 0 row = true := by decide +kernel
theorem delayed : WindowBounds.test 3 reflected = true := by decide +kernel

theorem spacing {u : BranchChart.U} {μ : ℝ}
    (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ) :
    let p := model u μ
    First p 0 witness ∧ FirstDown p 3 witness ∧
      First p 3 (mirror witness) ∧ FirstDown p 0 (mirror witness) := by
  have hl := Arrival.allowance hu fx h
  have a := WindowBounds.verify (m:=val u m₁) (μ:=μ) hu fx hl 0 enclosed immediate
  have b := WindowBounds.verify (m:=val u m₁) (μ:=μ) hu fx hl 3 conjugated delayed
  exact ⟨a,(WindowMirror.first_down _ _ _).mpr b,b,(WindowMirror.first_up _ _ _).mpr a⟩

theorem nominal :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      First (model u stop) 0 witness ∧ FirstDown (model u stop) 3 witness := by
  obtain ⟨u,hu,fx,_⟩ := VesicaFirst.certified
  have h := spacing (μ:=stop) hu fx (by simpa using Arrival.nontrivial.le)
  exact ⟨u,hu,fx,h.1,h.2.1⟩

#print axioms nominal
end TriOctagon.WindowExample
