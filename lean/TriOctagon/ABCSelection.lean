module

public import TriOctagon.ABCParameterSweep
public import TriOctagon.ABCBridge

/-! Combine the endpoint identification with the full patch tests.
The graph is unique in the tested domains. Other solutions outside
those domains do not enter this statement. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic
open Strip (V)

def Sections : Prop := ∀ k : Fin 16, ∀ j : Fin 8, Sweep.verified (8*k.val+j.val) = true

theorem Sections.all (h : Sections) (i : ℕ) (hi : i < 128) : Sweep.verified i = true := by
  have e := h ⟨i/8,by omega⟩ ⟨i%8,by omega⟩
  exact (Nat.div_add_mod i 8) ▸ e

theorem Sections.enclosures (h : Sections) {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Raw u := fun i hi => Sweep.all_three hu fx hi (h.all i hi)

def Selected (u : U) :=
  ∃ g, Graph (residual u) g ∧ Joined u (branch u g) ∧
    ∀ h, Graph (residual u) h → Set.EqOn h g corridor

theorem Sections.select (h : Sections) {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Selected u := by
  have hr := h.enclosures hu fx
  obtain ⟨g,hg,hj⟩ := join_dynamics hu fx hr
  exact ⟨g,hg,hj,fun _ he => graph_unique (supply_continuity hu fx hr) he hg⟩

theorem Sections.on_host (h : Sections) :
    ∃! u : U, Host u ∧ FlipJet.Mu u u = u ∧ Selected u := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := FlipJet.unique_host
  have hm := (FlipJet.host_model x).trans fx
  refine ⟨x,⟨hx,hm,h.select hx hm⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact hu y ⟨hy,(FlipJet.host_model y).symm.trans fy⟩

end TriOctagon.ABC
