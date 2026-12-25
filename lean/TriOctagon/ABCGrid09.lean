module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid06

/-! Direct interval checks for patches 72–79 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch72 : verified 72 = true := by decide +kernel
private theorem patch73 : verified 73 = true := by decide +kernel
private theorem patch74 : verified 74 = true := by decide +kernel
private theorem patch75 : verified 75 = true := by decide +kernel
private theorem patch76 : verified 76 = true := by decide +kernel
private theorem patch77 : verified 77 = true := by decide +kernel
private theorem patch78 : verified 78 = true := by decide +kernel
private theorem patch79 : verified 79 = true := by decide +kernel

theorem group9 (j : Fin 8) : verified (72 + j.val) = true := by
  fin_cases j
  · exact patch72
  · exact patch73
  · exact patch74
  · exact patch75
  · exact patch76
  · exact patch77
  · exact patch78
  · exact patch79

end TriOctagon.ABC.Sweep
