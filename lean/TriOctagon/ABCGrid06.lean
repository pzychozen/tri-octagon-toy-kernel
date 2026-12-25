module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid03

/-! Direct interval checks for patches 48–55 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch48 : verified 48 = true := by decide +kernel
private theorem patch49 : verified 49 = true := by decide +kernel
private theorem patch50 : verified 50 = true := by decide +kernel
private theorem patch51 : verified 51 = true := by decide +kernel
private theorem patch52 : verified 52 = true := by decide +kernel
private theorem patch53 : verified 53 = true := by decide +kernel
private theorem patch54 : verified 54 = true := by decide +kernel
private theorem patch55 : verified 55 = true := by decide +kernel

theorem group6 (j : Fin 8) : verified (48 + j.val) = true := by
  fin_cases j
  · exact patch48
  · exact patch49
  · exact patch50
  · exact patch51
  · exact patch52
  · exact patch53
  · exact patch54
  · exact patch55

end TriOctagon.ABC.Sweep
