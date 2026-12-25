module

public import TriOctagon.AxialUnit

/-! All three cyclic areas can be nonzero and have their correct signs,
while the sign of their sum is reversed. No rounding ties are needed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid
open AxialLedger Readouts

set_option exponentiation.threshold 1200

def t : ℝ := 1/2^28

def witness : Tri := fun i =>
  if i = 0 then ⟨1,1+t⟩ else if i = 1 then ⟨1+9*t,1+2*t⟩ else ⟨1+5*t,1+2*t⟩

theorem exact_inputs (i : Site) :
    Grid quantum (witness i).re ∧ Grid quantum (witness i).im := by
  have hg (n : ℕ) (hn : n ≤ 9) : Grid quantum (1+n*t) := by
    refine ⟨2^52 + n*2^24,1022,by rw [abs_le]; omega,?_⟩
    push_cast
    norm_num [quantum,t]
    ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl
  · simpa [witness] using And.intro (hg 0 (by decide)) (hg 1 (by decide))
  · simpa [witness] using And.intro (hg 9 (by decide)) (hg 2 (by decide))
  · simpa [witness,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
      using And.intro (hg 5 (by decide)) (hg 2 (by decide))

theorem true_sum : gamma witness = 1/2^54 := by
  norm_num [gamma,cA,cB,cC,area,witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]

theorem component1 {R : ℝ → ℝ} (h : Rounds quantum R) :
    report R witness 1 2 = 4*t := by
  have p := strict_cell h (a := (witness 1).re * (witness 2).im)
    4503599811919873 (by norm_num) (by norm_num)
    (by norm_num [witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide])
  have r := strict_cell h (a := (witness 2).re * (witness 1).im)
    4503599744811009 (by norm_num) (by norm_num)
    (by norm_num [witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide])
  rw [report,diff,p,r]
  have hg : Grid quantum (4*t) := by
    exact ⟨2^52,996,by norm_num,by norm_num [quantum,t]⟩
  convert h.fixed hg using 2
  norm_num [t]

theorem component2 {R : ℝ → ℝ} (h : Rounds quantum R) :
    report R witness 2 0 = 4*t := by
  have p := strict_cell h (a := (witness 2).re * (witness 0).im)
    4503599728033792 (by norm_num) (by norm_num)
    (by norm_num [witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide])
  have r := strict_cell h (a := (witness 0).re * (witness 2).im)
    4503599660924928 (by norm_num) (by norm_num)
    (by norm_num [witness,t,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide])
  rw [report,diff,p,r]
  have hg : Grid quantum (4*t) := by
    exact ⟨2^52,996,by norm_num,by norm_num [quantum,t]⟩
  convert h.fixed hg using 2
  norm_num [t]

theorem component3 {R : ℝ → ℝ} (h : Rounds quantum R) :
    report R witness 0 1 = -8*t - 16*t^2 := by
  have p := strict_cell h (a := (witness 0).re * (witness 1).im)
    4503599660924928 (by norm_num) (by norm_num)
    (by norm_num [witness,t])
  have r := strict_cell h (a := (witness 1).re * (witness 0).im)
    4503599795142657 (by norm_num) (by norm_num)
    (by norm_num [witness,t])
  rw [report,diff,p,r]
  have hg : Grid quantum (-8*t - 16*t^2) := by
    exact ⟨-(2^52+2^25),997,by norm_num,by norm_num [quantum,t]⟩
  convert h.fixed hg using 2
  norm_num [t]

def observed (R : ℝ → ℝ) (v : Tri) :=
  R (report R v 1 2 + report R v 2 0 + report R v 0 1)

theorem reversal {R : ℝ → ℝ} (h : Rounds quantum R) :
    gamma witness = 1/2^54 ∧ observed R witness = -(1/2^52) := by
  refine ⟨true_sum,?_⟩
  rw [observed,component1 h,component2 h,component3 h]
  have hg : Grid quantum (-(1/2^52)) :=
    ⟨-(2^52),970,by norm_num,by norm_num [quantum]⟩
  rw [show 4*t + 4*t + (-8*t - 16*t^2) = -(1/2^52) by norm_num [t]]
  exact h.fixed hg

end TriOctagon.AxialGrid
