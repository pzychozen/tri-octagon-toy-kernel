import Arrival
import VesicaProjection

noncomputable section
namespace TriOctagon.VesicaCapture
open Strip StripGraph StripNewton StripCase StripEndpoint
open Alternating Symmetry Filter Topology
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open Endpoint (stop)
open ABC (model)
open EntranceBox
open VesicaFlight (launch)

theorem identification (i : ZMod 3) :
    launch i = (2*Magnetic.input i + Magnetic.input 1) / (Real.sqrt 5:ℂ) := by
  have ha : Real.sqrt (9/5) = 3 / Real.sqrt 5 := by
    rw [Real.sqrt_div (by norm_num),show (9:ℝ) = 3^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hb : Real.sqrt (3/5) = Real.sqrt 3 / Real.sqrt 5 :=
    Real.sqrt_div (by norm_num) _
  have h₂ : (2:ZMod 3) ≠ 0 := by decide
  have h₃ : (2:ZMod 3) ≠ 1 := by decide
  have sites : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases sites i with rfl|rfl|rfl <;>
    apply Complex.ext <;>
    norm_num [launch,Magnetic.input,h₂,h₃,ha,hb,div_eq_mul_inv,← Complex.ofReal_inv] <;> ring

def Converges (p : Model) (z : V) : Prop :=
  Up (BranchChart.proj p.u (gauge p ((F p)^[300] launch))) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[300+2*n] launch) atTop (𝓝 (rotate c (input p z))) ∧
      Tendsto (fun n : ℕ => (F p)^[301+2*n] launch) atTop (𝓝 (rotate c (F p (input p z))))

variable {p : Model} {z : V} {u : BranchChart.U} {μ : ℝ}

theorem capture (hp : Parameters p) (ht : Tight z) (hz : z ∈ domain)
    (he : BranchChart.q p z = reflect z)
    (h : VesicaProjection.Data p ((F p)^[300] launch)) : Converges p z := by
  have hn := h.near ht
  have hv : AtPoint p ((F p)^[300] launch)
      (BranchChart.proj p.u (gauge p ((F p)^[300] launch))) := by
    refine ⟨h.nonzero,?_⟩
    simpa only [StripLift.decode,StripLift.read,basis.apply_symm_apply] using
      (StripLift.decode_read (host_pos hp 0) ((F p)^[300] launch)).symm
  refine ⟨hn.up ht,?_⟩
  let s (n : ℕ) := (F p)^[300+2*n] launch
  have hs (n : ℕ) : s (n+1) = F p (F p (s n)) := by
    unfold s
    rw [show 300+2*(n+1) = 300+2*n+1+1 by omega,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
  obtain ⟨U,δ,K,N,hU,ha,hb⟩ := enters_trap hp ht hz he s hs hv hn
  obtain ⟨c,hc,h₁,h₂⟩ := hU.at_entry (N:=300+2*N) (w:=launch) ha hb
  refine ⟨c,hc,(tendsto_add_atTop_iff_nat N).mp ?_,
    (tendsto_add_atTop_iff_nat N).mp ?_⟩
  · exact h₁.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] launch) (show 300+2*N+2*n = 300+2*(n+N) by omega))
  · exact h₂.congr' (Eventually.of_forall fun n =>
      congrArg (fun j : ℕ => (F p)^[j] launch) (show 300+2*N+1+2*n = 301+2*(n+N) by omega))

theorem midpoint (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ)
    (hz : Endpoint.Root u μ z) : Converges (model u μ) z := by
  have hp := Endpoint.params hu fx (Endpoint.symmetric hu fx (h.trans Arrival.within)).1
  have hl := Arrival.allowance hu fx h
  exact capture hp (Arrival.tight hp hl hz.1 hz.2) hz.1 hz.2
    ⟨hu,fx,VesicaFlight.propagate (u:=u) (m:=val u m₁) (μ:=μ)
      hl 300 VesicaFlight.starts VesicaFlight.flight⟩

#print axioms TriOctagon.VesicaCapture.midpoint
end TriOctagon.VesicaCapture
