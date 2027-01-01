import SmallSpan
import LargeSpan
import Rims

/-! The span is measured in the original arithmetic unit. The count is
of distinct positive heights through the first shared height, inclusive. -/
noncomputable section
namespace TriOctagon.HeightSpan
open SRGLevelRank SRGShared SRGFixedSummits SRGHilbert TwoDials

/-- No square-family restriction on the integer step. -/
theorem span_iff {k : ℕ} {h : ℝ} (hk : 1 < k)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    h - ((k:ℝ)+1) = ((Levels k h).ncard:ℝ) ↔ k = 8 := by
  constructor
  · intro e
    have a : h = (k:ℝ)+1+((Levels k h).ncard:ℝ) := by linarith
    rcases lt_or_ge k 35 with low|hi
    · exact SmallSpan.small hk low first a
    · exact (LargeSpan.no_match hi first a).elim
  · rintro rfl
    rw [first.unique eight_least,rank_eight]
    norm_num

theorem through_first {k : ℕ} {h m : ℝ} (hk : 1 < k)
    (first : IsLeast {z : ℝ | Shared k z} h)
    (bottom : IsLeast {z : ℝ | (fiber k z).Nonempty} m) :
    h - m = ((Levels k h).ncard:ℝ) ↔
    (Levels k h).ncard = (dial 1).ncard + (dial (-1)).ncard := by
  rw [bottom.unique (SmallSpan.bottom hk),span_iff hk first,card.1,card.2]
  exact (first_rank_24_iff hk first).symm

theorem eight :
    IsLeast {z : ℝ | (fiber 8 z).Nonempty} 9 ∧
    IsLeast {z : ℝ | Shared 8 z} 33 ∧
    (Levels 8 25).ncard = (dial 1).ncard ∧
    (Levels 8 33 \ Levels 8 25).ncard = (dial (-1)).ncard ∧
    (33:ℝ) - 9 = ((Levels 8 33).ncard:ℝ) := by
  refine ⟨?_,eight_least,?_,?_,?_⟩
  · have lo := SmallSpan.bottom (by decide : 1 < 8)
    norm_num at lo
    exact lo
  · rw [rank_previous_eight,card.1]
  · rw [rank_above_previous_eight,card.2]
  · rw [rank_eight]; norm_num

/-- One step in circular order changes the comparison family. -/
theorem next (v : ℂ) : (step*v)^12 = -(v^12) := by rw [mul_pow,half_step,neg_one_mul]

/-- Sending two consecutive ranks to neighboring marks already precludes
sending a whole contiguous band to a single dial. -/
theorem incompatible {c v : ℂ} (hc : c ≠ 0) (a : v ∈ dial c) :
    step*v ∉ dial c := by
  change v^12 = c at a
  change (step*v)^12 ≠ c
  rw [next,a]
  intro h
  exact hc (by linear_combination -h/2)

/-- A half-turn preserves the test family. -/
theorem opposite (v : ℂ) : (step^12*v)^12 = v^12 := by
  rw [half_step,neg_one_mul,show 12=2*6 by decide,pow_mul,pow_mul,neg_sq]

end TriOctagon.HeightSpan
