module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid10

/-! Direct interval checks for patches 104–111 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch104 : verified 104 = true := by decide +kernel
private theorem patch105 : verified 105 = true := by decide +kernel
private theorem patch106 : verified 106 = true := by decide +kernel
private theorem patch107 : verified 107 = true := by decide +kernel
private theorem patch108 : verified 108 = true := by decide +kernel
private theorem patch109 : verified 109 = true := by decide +kernel
private theorem patch110 : verified 110 = true := by decide +kernel
private theorem patch111 : verified 111 = true := by decide +kernel

theorem group13 (j : Fin 8) : verified (104 + j.val) = true := by
  fin_cases j
  · exact patch104
  · exact patch105
  · exact patch106
  · exact patch107
  · exact patch108
  · exact patch109
  · exact patch110
  · exact patch111

end TriOctagon.ABC.Sweep
