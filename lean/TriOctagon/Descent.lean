module

public import TriOctagon.Aligned
public import TriOctagon.Profile
public import TriOctagon.PreDescent
public import TriOctagon.SyncEdges

/-! Exact finite-domain descent and all equality states for NPC-02. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Symmetry

theorem sync_potential {x : Tri} (hx : Admitted x) :
    potential (phaseStep x) ≤ potential (stage x) := by
  have he : intensities (phaseStep x) = intensities (stage x) := by
    funext i
    simp only [intensities,phaseStep,stage,norm_step]
  rw [potential,potential,he]
  unfold energy edge
  linarith only [sync_edge hx 0 1,sync_edge hx 0 2,sync_edge hx 1 2]

theorem descent {x : Tri} (hx : Admitted x) :
    potential (phaseStep x) - potential x ≤ -(16869/20000)*prestageSq x := by
  linarith only [sync_potential hx,pre_decrease hx]

theorem monotone_step {x : Tri} (hx : Admitted x) :
    potential (phaseStep x) ≤ potential x := by
  have hp : 0 ≤ prestageSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [descent hx]

theorem equality {x : Tri} (hx : Admitted x) :
    potential (phaseStep x) = potential x ↔ stage x = x := by
  constructor
  · intro he
    have hp : 0 ≤ prestageSq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact zero_increment.mp (by linarith [descent hx])
  · intro hs
    obtain ⟨h,t,he⟩ := fixed_shape hx hs
    exact congrArg potential ((congrArg phaseStep he).trans ((orbit_steady h t).2.trans he.symm))

theorem fixed_circle :
    ∃! r : Site → ℝ, profile r ∧
      (∀ t, Admitted (rotate (rotor t) (realState r)) ∧
        phaseStep (rotate (rotor t) (realState r)) = rotate (rotor t) (realState r)) ∧
      ∀ x : Tri, Admitted x → (potential (phaseStep x) = potential x ↔
        ∃ t : ℝ, x = rotate (rotor t) (realState r)) := by
  obtain ⟨r,hr,hu⟩ := unique_profile
  refine ⟨r,⟨hr,orbit_steady hr,?_⟩,fun y hy => hu y hy.1⟩
  intro x hx
  constructor
  · intro he
    obtain ⟨h,t,ht⟩ := fixed_shape hx ((equality hx).mp he)
    rw [hu _ h] at ht
    exact ⟨t,ht⟩
  · rintro ⟨t,rfl⟩
    exact congrArg potential (orbit_steady hr t).2

end TriOctagon.NPC
