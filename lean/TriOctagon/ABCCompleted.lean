module

public import TriOctagon.ABCSelection
public import TriOctagon.ABCGrid13
public import TriOctagon.ABCGrid14
public import TriOctagon.ABCGrid15

/-! ABC-01 from the native step. No enclosures are supplied as hypotheses.
The host is identified in the fixed M2 host box. Graph uniqueness refers
to the prescribed normalized patches. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic

theorem sections_checked : Sections := by
  intro k
  fin_cases k
  · exact Sweep.group0
  · exact Sweep.group1
  · exact Sweep.group2
  · exact Sweep.group3
  · exact Sweep.group4
  · exact Sweep.group5
  · exact Sweep.group6
  · exact Sweep.group7
  · exact Sweep.group8
  · exact Sweep.group9
  · exact Sweep.group10
  · exact Sweep.group11
  · exact Sweep.group12
  · exact Sweep.group13
  · exact Sweep.group14
  · exact Sweep.group15

theorem raw_bounds_verified {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) : Raw u :=
  sections_checked.enclosures hu fx

theorem full_branch {u : U} (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Selected u := sections_checked.select hu fx

/-- One family from the local flip to the limit of the exact Fourier launch. -/
theorem continuation : ∃! u : U, Host u ∧ FlipJet.Mu u u = u ∧ Selected u :=
  sections_checked.on_host

end TriOctagon.ABC
