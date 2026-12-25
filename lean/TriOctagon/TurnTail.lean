module

public import TriOctagon.Capture
public import TriOctagon.TailEstimate

/-! The original turn and its neighborhood share the same limiting
amplitude profile. Each entrance can select its own limiting phase. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TurnTail
open Native Bearings Symmetry NPC Filter Topology

def Relaxes (x : State 3) (r : Site → ℝ) :=
  ∃ t : ℝ, (∀ j : ℕ, ‖phaseStep^[50+j] x - rotate (rotor t) (realState r)‖ ≤ TailEstimate.bound j) ∧
    Tendsto (fun n : ℕ => phaseStep^[n] x) atTop (𝓝 (rotate (rotor t) (realState r)))

theorem from_cone {x : State 3} (hx : StrictCone.inside (phaseStep^[50] x))
    {r : Site → ℝ} (hr : profile r) : Relaxes x r := by
  obtain ⟨t,ht,hl⟩ := TailEstimate.convergence (StrictCone.admitted hx) (Capture.narrow hx)
    (by linarith) hr
  refine ⟨t,fun j => ?_,(tendsto_add_atTop_iff_nat 50).mp ?_⟩
  · rw [Nat.add_comm 50 j, Function.iterate_add_apply]
    exact ht j
  · simpa only [← Function.iterate_add_apply] using hl

theorem interior {x : State 3} (hx : StrictCone.inside x) : x ∈ _root_.interior {z | Admitted z} :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (StrictCone.isOpen_inside.mem_nhds hx)
    (fun _ h => StrictCone.admitted h))

theorem original :
    1/100 < TurnOpen.turn Turning.initial ∧
    (∀ n : ℕ, n < 50 → ∀ i,
      87/100 < ‖pre (1/10) (1/60) phaseWells (phaseStep^[n] Turning.initial) i‖) ∧
    phaseStep^[50] Turning.initial ∈ _root_.interior {z | Admitted z} ∧
    ∃! r : Site → ℝ, profile r ∧ Relaxes Turning.initial r := by
  obtain ⟨r,hr,hu⟩ := unique_profile
  exact ⟨Capture.turns, Turning.lower_bound (Bool.and_eq_true_iff.mp Capture.checked).1,
    interior Capture.entrance,r,⟨hr,from_cone Capture.entrance hr⟩,fun _ h => hu _ h.1⟩

theorem neighborhood :
    ∃ U : Set (State 3), IsOpen U ∧ Turning.initial ∈ U ∧
    ∃! r : Site → ℝ, profile r ∧ ∀ x ∈ U, 1/100 < TurnOpen.turn x ∧
      phaseStep^[50] x ∈ _root_.interior {z | Admitted z} ∧ Relaxes x r := by
  obtain ⟨U,ho,hi,h⟩ := Capture.nearby
  obtain ⟨r,hr,hu⟩ := unique_profile
  refine ⟨U,ho,hi,r,⟨hr,fun x hx => ?_⟩,fun _ hh => hu _ hh.1⟩
  obtain ⟨ht,he,_⟩ := h x hx
  exact ⟨ht,interior he,from_cone he hr⟩

end TriOctagon.TurnTail
