module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid05

/-! Direct interval checks for patches 64–71 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch64 : verified 64 = true := by decide +kernel
private theorem patch65 : verified 65 = true := by decide +kernel
private theorem patch66 : verified 66 = true := by decide +kernel
private theorem patch67 : verified 67 = true := by decide +kernel
private theorem patch68 : verified 68 = true := by decide +kernel
private theorem patch69 : verified 69 = true := by decide +kernel
private theorem patch70 : verified 70 = true := by decide +kernel
private theorem patch71 : verified 71 = true := by decide +kernel

theorem group8 (j : Fin 8) : verified (64 + j.val) = true := by
  fin_cases j
  · exact patch64
  · exact patch65
  · exact patch66
  · exact patch67
  · exact patch68
  · exact patch69
  · exact patch70
  · exact patch71

end TriOctagon.ABC.Sweep
