import WindowBounds
import WindowMirror

/-! Exact first U+ visits on the reflected runs. Combined with the direct
visits and mirror law, this gives both windows on all four launches. -/
noncomputable section
namespace TriOctagon.WindowOther
open Flight
open Readouts (mirror)
open Alternating (Tri)
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open VesicaFirst (First)
open WindowMirror (FirstDown)
open VesicaFlight (launch launchBox)
open Endpoint (stop)
open ABC (model)

def flip (a : C) : C := (a.1, neg a.2)
def flipRow (a : Row) : Row := (flip a.1,flip a.2.1,flip a.2.2)
theorem covers_mirror {a : Row} {z : Tri} (h : Covers a z) :
    Covers (flipRow a) (mirror z) := by
  have zero : In (int 0) 0 := by simpa using exactInt 0
  have flipC {v : C} {c : ℂ} (hv : Contains v c) : Contains (flip v) (starRingEnd ℂ c) :=
    ⟨by simpa [flip] using hv.1,by simpa [neg,flip] using zero.sub hv.2⟩
  exact ⟨flipC h.1,flipC h.2.1,flipC h.2.2⟩

set_option maxRecDepth 90000
set_option maxHeartbeats 50000000

theorem reflected_centroid :
    WindowBounds.test 196 (flipRow start) = true := by decide +kernel

theorem reflected_midpoint :
    WindowBounds.test 199 (flipRow launchBox) = true := by decide +kernel

theorem both_faces {u : BranchChart.U} {μ : ℝ}
    (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ) :
    let p := model u μ
    (First p 197 Magnetic.input ∧ FirstDown p 196 Magnetic.input) ∧
    (First p 196 (mirror Magnetic.input) ∧ FirstDown p 197 (mirror Magnetic.input)) ∧
    (First p 198 launch ∧ FirstDown p 199 launch) ∧
    (First p 199 (mirror launch) ∧ FirstDown p 198 (mirror launch)) := by
  have hl := Arrival.allowance hu fx h
  have a := WindowBounds.verify (m:=val u m₁) (μ:=μ) hu fx hl 196
    (covers_mirror Flight.fourier) reflected_centroid
  have b := WindowBounds.verify (m:=val u m₁) (μ:=μ) hu fx hl 199
    (covers_mirror VesicaFlight.starts) reflected_midpoint
  obtain ⟨c,d⟩ := VesicaFirst.first hu fx h
  obtain ⟨e,f⟩ := WindowMirror.launches hu fx h
  exact ⟨⟨c,(WindowMirror.first_down _ _ _).mpr a⟩,⟨a,e⟩,
    ⟨d,(WindowMirror.first_down _ _ _).mpr b⟩,b,f⟩

#print axioms both_faces
end TriOctagon.WindowOther
