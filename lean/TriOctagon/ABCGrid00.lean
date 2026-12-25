module

public import TriOctagon.ABCScan

/-! Direct interval checks for patches 0–7 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch0 : verified 0 = true := by decide +kernel
private theorem patch1 : verified 1 = true := by decide +kernel
private theorem patch2 : verified 2 = true := by decide +kernel
private theorem patch3 : verified 3 = true := by decide +kernel
private theorem patch4 : verified 4 = true := by decide +kernel
private theorem patch5 : verified 5 = true := by decide +kernel
private theorem patch6 : verified 6 = true := by decide +kernel
private theorem patch7 : verified 7 = true := by decide +kernel

theorem group0 (j : Fin 8) : verified (0 + j.val) = true := by
  fin_cases j
  · exact patch0
  · exact patch1
  · exact patch2
  · exact patch3
  · exact patch4
  · exact patch5
  · exact patch6
  · exact patch7

end TriOctagon.ABC.Sweep
