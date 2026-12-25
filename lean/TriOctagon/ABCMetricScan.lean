module

public import TriOctagon.ABCMetric

/-! All 640 weighted row comparisons, preserving the first patch's
open positive endpoint by treating the last row separately. -/
@[expose] public section
namespace TriOctagon.ABC.MetricTest

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem all_checks (l : ℕ) (hl : l < 128) : ok l = true := by
  have h : ∀ i : Fin 128, ok i.val = true := by decide +kernel
  exact h ⟨l,hl⟩

end TriOctagon.ABC.MetricTest
