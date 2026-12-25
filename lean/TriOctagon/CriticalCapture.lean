module

public import TriOctagon.CriticalProjection

/-! Join the fixed M2 host to the final six-coordinate enclosure and the
phase-corrected two-cycle of the native recurrence. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CriticalCapture
open StripGraph (input)
open Alternating Strip StripNewton StripEndpoint Symmetry Filter Topology
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open Readouts (wx wy gamma)

def model (u : BranchChart.U) := paper u (val u m₁) (1/200)
def at300 (p : Model) := (F p)^[300] Magnetic.input

def Conclusion (p : Model) :=
    EntranceBox.X300 (BranchChart.proj p.u (gauge p (at300 p))) ∧
    Up (BranchChart.proj p.u (gauge p ((F p)^[301] Magnetic.input))) ∧
    ∃ z : V, z ∈ domain ∧ BranchChart.q p z = reflect z ∧ Up z ∧
      Exchanged p (input p z) ∧ ∃ c : ℂ, ‖c‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[301+2*n] Magnetic.input) atTop (𝓝 (rotate c (input p z))) ∧
      Tendsto (fun n : ℕ => (F p)^[302+2*n] Magnetic.input) atTop (𝓝 (rotate c (F p (input p z)))) ∧
      (0 < wx (rotate c (input p z)) ∧ 0 < wy (rotate c (input p z)) ∧
       gamma (rotate c (input p z)) < 0 ∧ wx (rotate c (F p (input p z))) < 0 ∧
       wy (rotate c (F p (input p z))) < 0 ∧ 0 < gamma (rotate c (F p (input p z))))

variable {u : BranchChart.U} (hu : Host u) (fu : Mu u u = u)
include hu fu

theorem parameter : Flight.In Flight.lambda (model u).l := by
  have h := CriticalSeed.parameter hu fu
  have he : (2:ℝ)^1408 = Flight.S := by simp only [Flight.S,Int.cast_pow,Int.cast_ofNat]
  rw [he] at h
  exact h

theorem capture (h : Flight.Covers Flight.finish (at300 (model u))) : Conclusion (model u) := by
  have hd : CriticalProjection.Data (model u) (at300 (model u)) := ⟨hu,fu,h⟩
  have hs := CriticalSeed.seed hu fu
  obtain ⟨he,z,hz,hq,ht,ha,c,hc,h₁,h₂⟩ := EntranceReadout.repaired hs hd.nonzero hd.saved
  have hp := hs.params (μ:=1/200) (by norm_num [StripCase.window])
  exact ⟨hd.saved,he,z,hz,hq,ht,ha,c,hc,h₁,h₂,EntranceReadout.flips hp hz hq hc⟩

omit hu fu in
theorem from_flight
    (h : ∀ x : BranchChart.U, Flight.In Flight.lambda (model x).l →
      Flight.Covers Flight.finish (at300 (model x))) :
    ∃! x : BranchChart.U, Host x ∧ Mu x x = x ∧ Conclusion (model x) := by
  obtain ⟨x,⟨hx,fx⟩,huniq⟩ := FlipJet.unique_host
  have hm := (FlipJet.host_model x).trans fx
  refine ⟨x,⟨hx,hm,capture hx hm (h x (parameter hx hm))⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact huniq y ⟨hy,(FlipJet.host_model y).symm.trans fy⟩

end TriOctagon.CriticalCapture
