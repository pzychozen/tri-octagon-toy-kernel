module

public import TriOctagon.ABCScan

/-! Direct interval checks for patches 8–15 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch8 : verified 8 = true := by decide +kernel
private theorem patch9 : verified 9 = true := by decide +kernel
private theorem patch10 : verified 10 = true := by decide +kernel
private theorem patch11 : verified 11 = true := by decide +kernel
private theorem patch12 : verified 12 = true := by decide +kernel
private theorem patch13 : verified 13 = true := by decide +kernel
private theorem patch14 : verified 14 = true := by decide +kernel
private theorem patch15 : verified 15 = true := by decide +kernel

theorem group1 (j : Fin 8) : verified (8 + j.val) = true := by
  fin_cases j
  · exact patch8
  · exact patch9
  · exact patch10
  · exact patch11
  · exact patch12
  · exact patch13
  · exact patch14
  · exact patch15

end TriOctagon.ABC.Sweep
