module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid08

/-! Direct interval checks for patches 88–95 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch88 : verified 88 = true := by decide +kernel
private theorem patch89 : verified 89 = true := by decide +kernel
private theorem patch90 : verified 90 = true := by decide +kernel
private theorem patch91 : verified 91 = true := by decide +kernel
private theorem patch92 : verified 92 = true := by decide +kernel
private theorem patch93 : verified 93 = true := by decide +kernel
private theorem patch94 : verified 94 = true := by decide +kernel
private theorem patch95 : verified 95 = true := by decide +kernel

theorem group11 (j : Fin 8) : verified (88 + j.val) = true := by
  fin_cases j
  · exact patch88
  · exact patch89
  · exact patch90
  · exact patch91
  · exact patch92
  · exact patch93
  · exact patch94
  · exact patch95

end TriOctagon.ABC.Sweep
