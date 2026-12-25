module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid00

/-! Direct interval checks for patches 24–31 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch24 : verified 24 = true := by decide +kernel
private theorem patch25 : verified 25 = true := by decide +kernel
private theorem patch26 : verified 26 = true := by decide +kernel
private theorem patch27 : verified 27 = true := by decide +kernel
private theorem patch28 : verified 28 = true := by decide +kernel
private theorem patch29 : verified 29 = true := by decide +kernel
private theorem patch30 : verified 30 = true := by decide +kernel
private theorem patch31 : verified 31 = true := by decide +kernel

theorem group3 (j : Fin 8) : verified (24 + j.val) = true := by
  fin_cases j
  · exact patch24
  · exact patch25
  · exact patch26
  · exact patch27
  · exact patch28
  · exact patch29
  · exact patch30
  · exact patch31

end TriOctagon.ABC.Sweep
