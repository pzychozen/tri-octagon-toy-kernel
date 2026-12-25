module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid07

/-! Direct interval checks for patches 80–87 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch80 : verified 80 = true := by decide +kernel
private theorem patch81 : verified 81 = true := by decide +kernel
private theorem patch82 : verified 82 = true := by decide +kernel
private theorem patch83 : verified 83 = true := by decide +kernel
private theorem patch84 : verified 84 = true := by decide +kernel
private theorem patch85 : verified 85 = true := by decide +kernel
private theorem patch86 : verified 86 = true := by decide +kernel
private theorem patch87 : verified 87 = true := by decide +kernel

theorem group10 (j : Fin 8) : verified (80 + j.val) = true := by
  fin_cases j
  · exact patch80
  · exact patch81
  · exact patch82
  · exact patch83
  · exact patch84
  · exact patch85
  · exact patch86
  · exact patch87

end TriOctagon.ABC.Sweep
