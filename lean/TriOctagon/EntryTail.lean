module

public import TriOctagon.FirstEntry

/-! First admission at 41 leaves nine additional contractions before
the published error envelope starts at update 50. -/
@[expose] public section
noncomputable section
namespace TriOctagon.EntryTail
open Native Bearings NPC Filter Topology CloseBox
open scoped Real

theorem nine : arcFactor^9*(π/12) < 1/4 := by
  have h : arcFactor ≤ 49/50 := by unfold arcFactor; linarith [Shell.sqrt2_bounds.1]
  exact lt_of_le_of_lt (mul_le_mul (pow_le_pow_left₀ arc_factor_range.1 h 9)
    (show π/12 ≤ 3.15/12 by linarith [Real.pi_lt_d2]) (by positivity) (by positivity))
    (by norm_num)

theorem narrow {q : State 3} (hq : near q) :
    ∃ a b : ℝ, Arc (phaseStep^[50] q) a b ∧ b-a < 1/4 := by
  have hx := (FirstEntry.first hq 41).mpr le_rfl
  obtain ⟨a,ha⟩ := admitted_arc hx
  obtain ⟨_,h⟩ := TailEstimate.arcs hx ha (by linarith)
  obtain ⟨u,v,hv,_,hw⟩ := h 9
  rw [← Function.iterate_add_apply] at hv
  rw [add_sub_cancel_left] at hw
  exact ⟨u,v,hv,hw.trans_lt nine⟩

theorem uniform :
    ∃! r : NPC.Site → ℝ, profile r ∧ ∀ q, near q →
      (0.01107607 ≤ TurnOpen.turn q ∧ TurnOpen.turn q ≤ 0.01107608) ∧
      (∀ n : ℕ, Admitted (phaseStep^[n] q) ↔ 41 ≤ n) ∧ TurnTail.Relaxes q r := by
  obtain ⟨r,hr,hu⟩ := unique_profile
  refine ⟨r,⟨hr,fun q hq => ⟨FirstEntry.early_turn hq,FirstEntry.first hq,?_⟩⟩,fun _ h => hu _ h.1⟩
  obtain ⟨u,v,ha,hw⟩ := narrow hq
  obtain ⟨t,ht,hl⟩ := TailEstimate.convergence ((FirstEntry.first hq 50).mpr (by decide))
    ha hw.le hr
  refine ⟨t,fun j => ?_,(tendsto_add_atTop_iff_nat 50).mp ?_⟩
  · rw [Nat.add_comm 50 j, Function.iterate_add_apply]
    exact ht j
  · simpa only [← Function.iterate_add_apply] using hl

end TriOctagon.EntryTail
