module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid11

/-! Direct interval checks for patches 112–119 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch112 : verified 112 = true := by decide +kernel
private theorem patch113 : verified 113 = true := by decide +kernel
private theorem patch114 : verified 114 = true := by decide +kernel
private theorem patch115 : verified 115 = true := by decide +kernel
private theorem patch116 : verified 116 = true := by decide +kernel
private theorem patch117 : verified 117 = true := by decide +kernel
private theorem patch118 : verified 118 = true := by decide +kernel
private theorem patch119 : verified 119 = true := by decide +kernel

theorem group14 (j : Fin 8) : verified (112 + j.val) = true := by
  fin_cases j
  · exact patch112
  · exact patch113
  · exact patch114
  · exact patch115
  · exact patch116
  · exact patch117
  · exact patch118
  · exact patch119

end TriOctagon.ABC.Sweep
