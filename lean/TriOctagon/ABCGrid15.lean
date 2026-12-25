module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid12

/-! Direct interval checks for patches 120–127 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch120 : verified 120 = true := by decide +kernel
private theorem patch121 : verified 121 = true := by decide +kernel
private theorem patch122 : verified 122 = true := by decide +kernel
private theorem patch123 : verified 123 = true := by decide +kernel
private theorem patch124 : verified 124 = true := by decide +kernel
private theorem patch125 : verified 125 = true := by decide +kernel
private theorem patch126 : verified 126 = true := by decide +kernel
private theorem patch127 : verified 127 = true := by decide +kernel

theorem group15 (j : Fin 8) : verified (120 + j.val) = true := by
  fin_cases j
  · exact patch120
  · exact patch121
  · exact patch122
  · exact patch123
  · exact patch124
  · exact patch125
  · exact patch126
  · exact patch127

end TriOctagon.ABC.Sweep
