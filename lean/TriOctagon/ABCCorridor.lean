module

public import TriOctagon.ABCBoth
public import TriOctagon.ABCMetricLift

/-! New extension of the branch connection. At every positive parameter
through the Fourier endpoint, the orbit is locally attracting modulo
one common rotation. The rate tends to one toward onset. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Alternating BranchChart Filter Topology
open Strip (V)
variable {u : FlipArithmetic.U} {g : ℝ → V} {μ : ℝ}

theorem both_sides (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hg : Graph (residual u) g) (hm : μ ∈ positive) :
    let y := slice u (branch u g μ)
    Attracting (model u μ) y ∧ Attracting (model u μ) (F (model u μ) y) := by
  obtain ⟨L,E,hd,hb⟩ := graph_rate hu fx hg hm
  have he := exchanged hu hg hm
  have ha := metric_lift (p:=model u μ) (y:=branch u g μ) (FlipJet.pos hu 0) he
    hd E (by linarith [hm.2] : 0 ≤ 1-μ/20) (by linarith [hm.1]) hb
  exact ⟨ha,phase_successor he ha⟩

def StableFamily (u : FlipArithmetic.U) (g : ℝ → V) := Graph (residual u) g ∧
  Joined u (branch u g) ∧
  ∀ μ ∈ positive, let z := branch u g μ; let p := model u μ
    Rate u μ z ∧ Attracting p (slice u z) ∧ Attracting p (F p (slice u z))

theorem stable_family (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hg : Graph (residual u) g) (hj : Joined u (branch u g)) : StableFamily u g :=
  ⟨hg,hj,fun _ hm => ⟨graph_rate hu fx hg hm,both_sides hu fx hg hm⟩⟩

/-- The same family that issues from M2 and receives the M3 Fourier launch.
There is no supplied derivative estimate or assumed interior stability. -/
theorem attracting_corridor :
    ∃! u : FlipArithmetic.U, Host u ∧ FlipJet.Mu u u = u ∧
      ∃ g, StableFamily u g ∧ ∀ h, Graph (residual u) h → Set.EqOn h g corridor := by
  obtain ⟨u,⟨hu,fx,g,hg,hj,huniq⟩,unique⟩ := continuation
  refine ⟨u,⟨hu,fx,g,stable_family hu fx hg hj,huniq⟩,?_⟩
  rintro v ⟨hv,fv,h,⟨hh,hc,_⟩,un⟩
  exact unique v ⟨hv,fv,h,hh,hc,un⟩

end TriOctagon.ABC
