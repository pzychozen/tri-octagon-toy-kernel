module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid04

/-! Direct interval checks for patches 56–63 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch56 : verified 56 = true := by decide +kernel
private theorem patch57 : verified 57 = true := by decide +kernel
private theorem patch58 : verified 58 = true := by decide +kernel
private theorem patch59 : verified 59 = true := by decide +kernel
private theorem patch60 : verified 60 = true := by decide +kernel
private theorem patch61 : verified 61 = true := by decide +kernel
private theorem patch62 : verified 62 = true := by decide +kernel
private theorem patch63 : verified 63 = true := by decide +kernel

theorem group7 (j : Fin 8) : verified (56 + j.val) = true := by
  fin_cases j
  · exact patch56
  · exact patch57
  · exact patch58
  · exact patch59
  · exact patch60
  · exact patch61
  · exact patch62
  · exact patch63

end TriOctagon.ABC.Sweep
