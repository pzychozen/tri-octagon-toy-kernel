module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid01

/-! Direct interval checks for patches 32–39 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch32 : verified 32 = true := by decide +kernel
private theorem patch33 : verified 33 = true := by decide +kernel
private theorem patch34 : verified 34 = true := by decide +kernel
private theorem patch35 : verified 35 = true := by decide +kernel
private theorem patch36 : verified 36 = true := by decide +kernel
private theorem patch37 : verified 37 = true := by decide +kernel
private theorem patch38 : verified 38 = true := by decide +kernel
private theorem patch39 : verified 39 = true := by decide +kernel

theorem group4 (j : Fin 8) : verified (32 + j.val) = true := by
  fin_cases j
  · exact patch32
  · exact patch33
  · exact patch34
  · exact patch35
  · exact patch36
  · exact patch37
  · exact patch38
  · exact patch39

end TriOctagon.ABC.Sweep
