module

public import TriOctagon.OuterInventory
public import TriOctagon.OuterData

/-! All five finite incidence and support inventories. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterCases
open Shell RidgeClosure FacetStars OuterSigns OuterInventory OuterData
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem validA : valid 18 facesA := by decide +kernel

theorem caseA {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Inventory (generators 18 rowsA t) facesA :=
  of_support closedA validA (support_ok supportA ht)

theorem validC1 : valid 42 facesC1 := by decide +kernel

theorem caseC1 {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Inventory (generators 42 rowsC1 t) facesC1 :=
  of_support closedC1 validC1 (support_ok supportC1 ht)

theorem validT : valid 42 facesT := by decide +kernel

theorem caseT {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Inventory (generators 42 rowsT t) facesT :=
  of_support closedT validT (support_ok supportT ht)

theorem validC2 : valid 42 facesC2 := by decide +kernel

theorem caseC2 {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Inventory (generators 42 rowsC2 t) facesC2 :=
  of_support closedC2 validC2 (support_ok supportC2 ht)

theorem validB : valid 18 facesB := by decide +kernel

theorem caseB {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Inventory (generators 18 rowsB t) facesB :=
  of_support closedB validB (support_ok supportB ht)

def histogram (M : Census) : ℕ × ℕ × ℕ × ℕ :=
  (M.length, M.countP (fun f => f.length == 3),
    M.countP (fun f => f.length == 4), M.countP (fun f => f.length == 6))

theorem sizes : histogram facesA = (32,32,0,0) ∧ histogram facesC1 = (56,36,18,2) ∧
    histogram facesT = (44,24,12,8) ∧ histogram facesC2 = (50,24,24,2) ∧
    histogram facesB = (20,8,12,0) := by decide +kernel

end TriOctagon.OuterCases
