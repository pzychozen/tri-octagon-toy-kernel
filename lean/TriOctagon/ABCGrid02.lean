module

public import TriOctagon.ABCScan

/-! Direct interval checks for patches 16–23 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch16 : verified 16 = true := by decide +kernel
private theorem patch17 : verified 17 = true := by decide +kernel
private theorem patch18 : verified 18 = true := by decide +kernel
private theorem patch19 : verified 19 = true := by decide +kernel
private theorem patch20 : verified 20 = true := by decide +kernel
private theorem patch21 : verified 21 = true := by decide +kernel
private theorem patch22 : verified 22 = true := by decide +kernel
private theorem patch23 : verified 23 = true := by decide +kernel

theorem group2 (j : Fin 8) : verified (16 + j.val) = true := by
  fin_cases j
  · exact patch16
  · exact patch17
  · exact patch18
  · exact patch19
  · exact patch20
  · exact patch21
  · exact patch22
  · exact patch23

end TriOctagon.ABC.Sweep
