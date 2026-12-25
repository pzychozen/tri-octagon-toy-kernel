module

public import TriOctagon.HistoryRows

/-! HISTORY §6. Accounting consequences of a one-stop observer policy.
These are conditional facts about the reported counts. -/
@[expose] public section
namespace TriOctagon.Comparison

/-- If an observer refuses once at each s i in 1,…,N and stays unavailable
for the rest of its lane, maximal missing count forces all stops to
occur at the first advance. -/
theorem maximum_missing {N k : ℕ} {s : Fin k → ℕ}
    (h : ∀ i, 1 ≤ s i ∧ s i ≤ N) :
    (∑ i, (N-s i)) = k*(N-1) ↔ ∀ i, s i = 1 := by
  have hc : ∑ _i : Fin k, (N-1) = k*(N-1) := by simp
  rw [← hc]
  constructor
  · intro he j
    by_contra hj
    have strict : (∑ i, (N-s i)) < ∑ _i : Fin k, (N-1) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact Nat.sub_le_sub_left (h i).1 _
      · exact ⟨j,Finset.mem_univ j,by obtain ⟨_,_⟩ := h j; omega⟩
    exact strict.ne he
  · intro hs
    simp only [hs]

/-- EMA cannot use the failed memory value even on the refusal tick. -/
theorem dependent_missing {k : ℕ} (s : Fin k → ℕ) (N : ℕ) :
    (∑ i, (N-s i + 1)) = (∑ i, (N-s i)) + k := by
  simp [Finset.sum_add_distrib]

/-- Compute the successful totals for memory, EMA, staged and C by
removing each lane's refusals and missing values from the full population.
No unavailable entry is filled with zero. -/
theorem p3_counts (s : Fin 9 → ℕ) (h : ∀ i, 1 ≤ s i ∧ s i ≤ 1024)
    (hm : (∑ i, (1024-s i)) = 9207) :
    (∀ i, s i = 1) ∧
    (∑ i, (1024-s i + 1)) = 9216 ∧
    3*25*(1024+1) - 9 - (∑ i, (1024-s i)) = 67659 ∧
    3*25*(1024+1) - 3081 - (∑ i, (1024-s i + 1)) = 64578 ∧
    3*25*(1024+1) - 7489 = 69386 ∧
    3*25*(1024+1) - 4384 = 72491 := by
  refine ⟨(maximum_missing h).mp (by rw [hm]),?_⟩
  rw [dependent_missing s,hm]
  norm_num

end TriOctagon.Comparison
