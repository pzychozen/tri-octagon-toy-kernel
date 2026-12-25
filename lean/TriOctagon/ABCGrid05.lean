module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid02

/-! Direct interval checks for patches 40–47 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch40 : verified 40 = true := by decide +kernel
private theorem patch41 : verified 41 = true := by decide +kernel
private theorem patch42 : verified 42 = true := by decide +kernel
private theorem patch43 : verified 43 = true := by decide +kernel
private theorem patch44 : verified 44 = true := by decide +kernel
private theorem patch45 : verified 45 = true := by decide +kernel
private theorem patch46 : verified 46 = true := by decide +kernel
private theorem patch47 : verified 47 = true := by decide +kernel

theorem group5 (j : Fin 8) : verified (40 + j.val) = true := by
  fin_cases j
  · exact patch40
  · exact patch41
  · exact patch42
  · exact patch43
  · exact patch44
  · exact patch45
  · exact patch46
  · exact patch47

end TriOctagon.ABC.Sweep
