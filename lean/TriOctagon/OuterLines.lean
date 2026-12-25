module

public import TriOctagon.OuterEnvelope
public import TriOctagon.Meetings

/-! Indexing the checked affine data by the folded shell’s actual exits. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OuterLines
open Shell OuterSigns OuterData OuterEnvelope
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def table : List Meetings.Label :=
  [(0,6,false),(0,4,false),(2,0,true),(2,0,false),(2,5,false),(2,3,false),(0,1,false),(0,2,false),(0,3,false),(0,5,false),(0,0,true),(0,0,false),(1,6,false),(1,4,false),(0,5,true),(0,3,true),(1,6,true),(1,4,true),(0,2,true),(0,1,true),(0,4,true),(0,6,true),(2,5,true),(2,3,true),(1,1,false),(1,2,false),(1,3,false),(1,5,false),(1,0,true),(1,0,false),(2,6,false),(2,4,false),(1,5,true),(1,3,true),(2,6,true),(2,4,true),(1,2,true),(1,1,true),(2,1,false),(2,2,false),(2,2,true),(2,1,true)]
def label (i : Fin 42) := table.getD i.val (0,0,false)

theorem bijective : Function.Bijective label := by
  constructor
  · change ∀ ⦃i j : Fin 42⦄, label i = label j → i = j
    decide +kernel
  · change ∀ q : Meetings.Label, ∃ i : Fin 42, label i = q
    decide +kernel

theorem coordinate (x : ℝ) (i : Fin 42) :
    field x i = Meetings.position (2*x) (label i) - axis := by
  fin_cases i <;>
    norm_num [field,lines,vec,restore,val,Meetings.position,Meetings.chart,
      Meetings.height,Meetings.kind,Meetings.sign,Meetings.positive,Meetings.abscissa,
      Meetings.magnitude,Meetings.diagP,Meetings.diagM,Meetings.r,panel,axis,label,
      table,Prod.ext_iff] <;> repeat' first | constructor | ring1

theorem sphere (x : ℝ) (i : Fin 42) :
    distanceSq (field x i) 0 = 1/3+x^2 := by
  have hh := Meetings.common_radius (2*x) (label i)
  rw [coordinate]
  simp [distanceSq,axis] at hh ⊢
  linarith

def rot (i : ℕ) := ([12,13,10,11,9,8,24,25,26,27,28,29,30,31,32,33,34,35,36,37,17,16,14,15,38,39,5,4,2,3,0,1,22,23,21,20,40,41,6,7,18,19] : List ℕ).getD i 0
def flip (i : ℕ) := ([21,20,3,2,22,23,19,18,15,14,11,10,16,17,9,8,12,13,7,6,1,0,4,5,37,36,33,32,29,28,34,35,27,26,30,31,25,24,41,40,39,38] : List ℕ).getD i 0

theorem action : ∀ i : Fin 42,
    rot i.val < 42 ∧ flip i.val < 42 ∧
    table.getD (rot i.val) (0,0,false) = ((label i).1+1,(label i).2) ∧
    table.getD (flip i.val) (0,0,false) =
      ((label i).1,(label i).2.1,!(label i).2.2) := by decide +kernel

end TriOctagon.OuterLines
