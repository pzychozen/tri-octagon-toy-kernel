module

public import TriOctagon.ABCRecords

/-! Arithmetic verification of 128 box tests, 127 center distances and
the two narrow refinements. All computations reduce inside the kernel. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC

set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private theorem block0 : ∀ j : Fin 8, Pass (sheet0 j) := by decide +kernel
private theorem block1 : ∀ j : Fin 8, Pass (sheet1 j) := by decide +kernel
private theorem block2 : ∀ j : Fin 8, Pass (sheet2 j) := by decide +kernel
private theorem block3 : ∀ j : Fin 8, Pass (sheet3 j) := by decide +kernel
private theorem block4 : ∀ j : Fin 8, Pass (sheet4 j) := by decide +kernel
private theorem block5 : ∀ j : Fin 8, Pass (sheet5 j) := by decide +kernel
private theorem block6 : ∀ j : Fin 8, Pass (sheet6 j) := by decide +kernel
private theorem block7 : ∀ j : Fin 8, Pass (sheet7 j) := by decide +kernel
private theorem block8 : ∀ j : Fin 8, Pass (sheet8 j) := by decide +kernel
private theorem block9 : ∀ j : Fin 8, Pass (sheet9 j) := by decide +kernel
private theorem block10 : ∀ j : Fin 8, Pass (sheet10 j) := by decide +kernel
private theorem block11 : ∀ j : Fin 8, Pass (sheet11 j) := by decide +kernel
private theorem block12 : ∀ j : Fin 8, Pass (sheet12 j) := by decide +kernel
private theorem block13 : ∀ j : Fin 8, Pass (sheet13 j) := by decide +kernel
private theorem block14 : ∀ j : Fin 8, Pass (sheet14 j) := by decide +kernel
private theorem block15 : ∀ j : Fin 8, Pass (sheet15 j) := by decide +kernel

theorem pass (i : Fin 128) : Pass (record i.val) := by
  have h (k : Fin 16) : ∀ j : Fin 8, Pass (sheets k j) := by
    fin_cases k
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
  exact h _ _

theorem adjacent : ∀ i : Fin 127, Near (record i.val).c (record (i.val+1)).c := by decide +kernel

theorem onset_pass : Refined (record 0) onsetTarget onsetResidual := by decide +kernel
theorem endpoint_pass : Refined (record 127) endpointTarget endpointResidual := by decide +kernel

end TriOctagon.ABC
