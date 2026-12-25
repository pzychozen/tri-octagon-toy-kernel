module

public import TriOctagon.ABCAttracting
public import TriOctagon.FlightTheorem
public import TriOctagon.StripLift

/-! Relate both independently proved dynamical results to one graph.
The derivative estimate on the terminal strip is for the quotient in
its changed norm. It makes no assertion in the untested middle. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Alternating Symmetry
open BranchChart (slice q)
open Strip (V reflect)

variable {u : U} {f z : ℝ → V}

/-- The actual Fourier limit uses the terminal member of this family. -/
def Receives (u : U) (z : ℝ → V) :=
  let p := model u (1/200)
  let y := slice u (z (1/200))
  StripEndpoint.Up (BranchChart.proj u (gauge p ((F p)^[301] Magnetic.input))) ∧
  ∃ c : ℂ, ‖c‖ = 1 ∧
    Tendsto (fun n : ℕ => (F p)^[301+2*n] Magnetic.input) atTop (𝓝 (rotate c y)) ∧
    Tendsto (fun n : ℕ => (F p)^[302+2*n] Magnetic.input) atTop (𝓝 (rotate c (F p y)))

theorem Connection.fourier (h : Connection u z) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Receives u z := by
  obtain ⟨_,he,w,_,hw,hb,_,c,hc,h₁,h₂,_⟩ :=
    CriticalCapture.capture hu fx (Flight.at_300 u (CriticalCapture.parameter hu fx))
  have hq : q (model u (1/200)) w = reflect w := hw
  have hw' := h.identity w (CaptureSlope.Closed.of_up hb)
    (by rw [hq,BranchChart.equivariant,hq,Strip.involution])
  subst w
  exact ⟨he,c,hc,h₁,h₂⟩

def StableStrip (u : U) (z : ℝ → V) :=
  ∀ μ ∈ StripPath.I,
    (∃ d : Strip.M, HasFDerivAt (q (model u μ) ∘ q (model u μ)) (Strip.J d) (z μ) ∧
      ‖Strip.changed d‖ < 9601/10000) ∧
    ∀ᶠ y in 𝓝 (z μ), Tendsto
      (fun n : ℕ => (q (model u μ) ∘ q (model u μ))^[n] y) atTop (𝓝 (z μ))

theorem Connection.strip (h : Connection u z) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    StableStrip u z := by
  have hm : StripPath.I ⊆ positive := fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1,ht.2⟩
  intro μ ht
  exact (StripPath.connected (CriticalSeed.seed hu fx) (h.continuous.mono
    (fun _ hv => included (hm hv))) (fun _ hv => (h.exchange _ (hm hv)).1)
    (fun _ hb => h.identity _ (CaptureSlope.Closed.of_up hb)) ht).2

theorem Connection.native_strip (h : Connection u z) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ μ ∈ StripPath.I, Attracting (model u μ) (slice u (z μ)) := by
  have hm : StripPath.I ⊆ positive := fun _ ht => ⟨lt_of_lt_of_le (by norm_num) ht.1,ht.2⟩
  intro μ ht
  exact (StripLift.connected_strip (CriticalSeed.seed hu fx) (h.continuous.mono
    (fun _ hv => included (hm hv))) (fun _ hv => (h.exchange _ (hm hv)).1)
    (fun _ hb => h.identity _ (CaptureSlope.Closed.of_up hb)) ht).2.2

theorem Connection.starting (h : Connection u z) (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), Alternates (model u μ) (slice u (z μ)) := by
  obtain ⟨s,hs⟩ := start hu fx
  obtain ⟨b,hb⟩ := hs.lift hu
  have hl := h.germ _ (hs.oriented hu fx hb) (hs.normalized hu hb)
  filter_upwards [hl,hs.alternates hu fx hb] with μ he ha
  rw [he]
  exact ha

structure Joined (u : U) (z : ℝ → V) : Prop extends Connection u z where
  near : ∀ᶠ μ in 𝓝[>] (0:ℝ), Alternates (model u μ) (slice u (z μ))
  terminal : StableStrip u z
  nativeTerminal : ∀ μ ∈ StripPath.I, Attracting (model u μ) (slice u (z μ))
  period : ∀ μ ∈ positive, let y := slice u (z μ); F (model u μ) (F (model u μ) y) = y ∧ F (model u μ) y ≠ y
  arrival : Receives u z
  extension : ∀ μ ∈ positive, ∃ w : ℝ → V, w μ = z μ ∧ AnalyticAt ℝ w μ ∧
    w =ᶠ[𝓝[corridor] μ] z ∧ ∀ᶠ b in 𝓝 μ,
      q (model u b) (w b) = reflect (w b) ∧ 0 < projection u (w b)

theorem join_dynamics (hu : Host u) (fx : FlipJet.Mu u u = u) (h : Raw u) :
    ∃ g, Graph (residual u) g ∧ Joined u (branch u g) := by
  obtain ⟨g,hg,hc⟩ := certified hu fx h
  exact ⟨g,hg,hc,hc.starting hu fx,hc.strip hu fx,hc.native_strip hu fx,
    fun μ hm => (hc.regular μ hm).primitive,hc.fourier hu fx,
    fun _ hs => analytic hu (supply_continuity hu fx h) hg hs⟩

end TriOctagon.ABC
