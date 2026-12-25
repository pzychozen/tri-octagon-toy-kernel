module

public import TriOctagon.ABCScan
public import TriOctagon.ABCGrid09

/-! Direct interval checks for patches 96–103 of ABC. -/
@[expose] public section
namespace TriOctagon.ABC.Sweep

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

private theorem patch96 : verified 96 = true := by decide +kernel
private theorem patch97 : verified 97 = true := by decide +kernel
private theorem patch98 : verified 98 = true := by decide +kernel
private theorem patch99 : verified 99 = true := by decide +kernel
private theorem patch100 : verified 100 = true := by decide +kernel
private theorem patch101 : verified 101 = true := by decide +kernel
private theorem patch102 : verified 102 = true := by decide +kernel
private theorem patch103 : verified 103 = true := by decide +kernel

theorem group12 (j : Fin 8) : verified (96 + j.val) = true := by
  fin_cases j
  · exact patch96
  · exact patch97
  · exact patch98
  · exact patch99
  · exact patch100
  · exact patch101
  · exact patch102
  · exact patch103

end TriOctagon.ABC.Sweep
