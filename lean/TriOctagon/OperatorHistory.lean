module

public import TriOctagon.SignedGrid
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! SRG Origins §§7–8. The grid spacing, step and compression constants
are the ones in the worked example, distinct from the later OC02 settings. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OperatorHistory

-- Fixed minor circle at major angle π/4, projected onto its radial plane.
def sample (r t : ℝ) : ℝ × ℝ × ℝ :=
  ((2+r*Real.cos t)*Real.cos (Real.pi/4),
    (2+r*Real.cos t)*Real.sin (Real.pi/4), r*Real.sin t)

theorem section_circle (r t : ℝ) :
    let p := sample r t
    p.1 = p.2.1 ∧
    (p.1-2*Real.cos (Real.pi/4))^2 + (p.2.1-2*Real.sin (Real.pi/4))^2 +
      p.2.2^2 = r^2 := by
  dsimp only [sample]
  constructor
  · rw [Real.cos_pi_div_four,Real.sin_pi_div_four]
  · linear_combination (r*Real.cos t)^2 * Real.sin_sq_add_cos_sq (Real.pi/4) +
      r^2 * Real.sin_sq_add_cos_sq t

abbrev Site := Fin 3
def impulse (i j : Site) : ℝ := if i = 1 ∧ j = 1 then 1 else 0

def lap (x : Site → Site → ℝ) (i j : Site) :=
  x (i+1) j + x (i-1) j + x i (j+1) + x i (j-1) - 4*x i j

def grid (x : Site → Site → ℝ) (i j : Site) :=
  x i j + lap x i j/10 + SignedGrid.h (x i j)

def center := 3/5 + SignedGrid.h 1
def offset : ℝ := 1/1000000000
def cap (q : ℝ) := min (Real.exp 9) (max (Real.exp (-9)) q)
def paper (x : ℝ) :=
  if x = 0 then 1 else if 0 < x then cap (x+offset) else cap (|x|+offset)⁻¹
def signed (x : ℝ) :=
  if x = 0 then 0 else if 0 < x then cap (x+offset) else -cap (|x|+offset)

theorem stencil (i j : Site) :
    lap impulse i j = if i = 1 ∧ j = 1 then -4 else if i = 1 ∨ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [lap,impulse,Fin.reduceFinMk] <;> decide

theorem precursor (i j : Site) :
    grid impulse i j = if i = 1 ∧ j = 1 then center else if i = 1 ∨ j = 1 then 1/10 else 0 := by
  rw [grid,stencil]
  by_cases h : i = 1 ∧ j = 1
  · simp [impulse,h,center]; ring
  · by_cases e : i = 1 ∨ j = 1 <;> norm_num [impulse,h,e]

theorem inactive {x : ℝ} (lo : 1/10 ≤ x) (hi : x ≤ 4/5) :
    paper x = x+offset ∧ signed x = x+offset := by
  have hx : 0 < x := by linarith
  have ht : (10:ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp 9]
  have he : Real.exp (-9) ≤ x+offset := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    unfold offset
    nlinarith
  have hu : x+offset ≤ Real.exp 9 := by unfold offset; linarith
  simp [paper,signed,hx,hx.ne',cap,max_eq_right he,min_eq_right hu]

theorem example_pair (i j : Site) :
    let x := grid impulse i j
    (paper x,signed x) =
      if i = 1 ∧ j = 1 then (center+offset,center+offset)
      else if i = 1 ∨ j = 1 then (1/10+offset,1/10+offset) else (1,0) := by
  dsimp only
  rw [precursor]
  split
  · obtain ⟨a,b⟩ := inactive (x:=center)
      (by unfold center; linarith [SignedGrid.h_nonneg (by norm_num : (0:ℝ) ≤ 1)])
      (by unfold center; linarith [SignedGrid.h_bound (by norm_num : (0:ℝ) ≤ 1)])
    exact Prod.ext a b
  · split
    · obtain ⟨a,b⟩ := inactive (x:=1/10) (by norm_num) (by norm_num)
      exact Prod.ext a b
    · simp [paper,signed]

-- March Infinity, before application of the two gains. Inputs are the row
-- and its incoming neighbor means, on a row which has neighbors.
def exchange (c : ℝ) (x m : ℝ × ℝ) :=
  (x.1 + 0.15*(m.1-x.1) + 0.01*c*x.2, x.2 + 0.075*(m.2-x.2) + 0.01*c*x.1)

theorem swap_iff (c : ℝ) (x m : ℝ × ℝ) :
    exchange c x.swap m.swap = (exchange c x m).swap ↔ m = x := by
  simp only [exchange,Prod.swap,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    exact Prod.ext (by linarith) (by linarith)
  · intro h
    rw [h]
    constructor <;> ring

-- July and the rebuilt March graph both use this coordinate update. The
-- difference argument is the incoming neighbor mean minus the current site.
def position (x m : ℝ) := x + 0.05*(m-x) + 0.15*Real.tanh (m-x)

theorem mean_bound (x : ℝ) {u v : ℝ} (h : u ≤ v) :
    0.05*(v-u) ≤ position x v - position x u := by
  have ht := SignedGrid.h_mono (sub_le_sub_right h x)
  unfold SignedGrid.h at ht
  unfold position
  linarith

theorem same_motion (x u v : ℝ) : position x u = position x v ↔ u = v := by
  constructor
  · intro he
    rcases le_total u v with h | h
    · linarith [mean_bound x h]
    · linarith [mean_bound x h]
  · intro he
    rw [he]

end TriOctagon.OperatorHistory
