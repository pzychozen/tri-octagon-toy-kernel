import VesicaCapture
import VesicaRecognition

/-! Two launches, with separate recognition and convergence certificates. -/

noncomputable section
namespace TriOctagon.VesicaPair
open Strip StripEndpoint
open Alternating
open FlipArithmetic (Host val)
open FlipJet (Mu m₁)
open Endpoint (stop)
open ABC (model)
open VesicaFlight (launch)
open VesicaCapture (Converges)

def Recognized (p : Model) (n : ℕ) (w : Tri) : Prop :=
  anchor p ((F p)^[n] w) ≠ 0 ∧
  Up (BranchChart.proj p.u (gauge p ((F p)^[n] w)))

variable {u : BranchChart.U} {μ : ℝ}

theorem visits (hu : Host u) (fx : Mu u u = u) (h : |μ-stop| ≤ Arrival.δ) :
    Recognized (model u μ) 197 Magnetic.input ∧ Recognized (model u μ) 198 launch := by
  have hl := Arrival.allowance hu fx h
  have hc : VesicaRecognition.Data false (model u μ)
      ((F (model u μ))^[197] Magnetic.input) := by
    exact ⟨hu,fx,VesicaEntrance.propagate (u:=u) (m:=val u m₁) (μ:=μ)
      hl false 197 Flight.fourier VesicaEntrance.fourier_flight⟩
  have ho : VesicaRecognition.Data true (model u μ)
      ((F (model u μ))^[198] launch) := by
    exact ⟨hu,fx,VesicaEntrance.propagate (u:=u) (m:=val u m₁) (μ:=μ)
      hl true 198 VesicaFlight.starts VesicaEntrance.midpoint_flight⟩
  exact ⟨⟨hc.nonzero,hc.up⟩,ho.nonzero,ho.up⟩

def Shared (p : Model) (z : V) : Prop :=
  Recognized p 197 Magnetic.input ∧ Recognized p 198 launch ∧
    Arrival.Arrives p Magnetic.input z ∧ Converges p z

theorem neighborhood :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧ 0 < Arrival.δ ∧
        ∀ t, |t-stop| ≤ Arrival.δ →
          Endpoint.Persists u y t ∧ Shared (model u t) (y t) := by
  obtain ⟨u,hu,fx,g,y,hg,he,_,ha,hs,ht⟩ := Endpoint.continuation
  refine ⟨u,hu,fx,g,y,hg,he,Arrival.nontrivial,?_⟩
  intro t h
  obtain ⟨hi,hj⟩ := Endpoint.symmetric hu fx (h.trans Arrival.within)
  have hst := hs t ⟨hj.1,hj.2.le⟩
  obtain ⟨hc,ho⟩ := visits hu fx h
  exact ⟨⟨hst,(ht t hi).2.2.1,(ht t hi).2.2.2,Endpoint.native_analytic (ha t hj) hst⟩,
    hc,ho,Arrival.launch hu fx h (ht t hi).1,VesicaCapture.midpoint hu fx h (ht t hi).1⟩

theorem nominal :
    ∃ u : BranchChart.U, Host u ∧ Mu u u = u ∧
      ∃ z, Shared (model u stop) z := by
  obtain ⟨u,hu,fx,_,y,_,_,hd,h⟩ := neighborhood
  exact ⟨u,hu,fx,y stop,(h stop (by simpa using hd.le)).2⟩

#print axioms TriOctagon.VesicaPair.neighborhood
#print axioms TriOctagon.VesicaPair.nominal
end TriOctagon.VesicaPair
