module

public import TriOctagon.Scaffold
public import TriOctagon.Shell
public import Mathlib.Analysis.Convex.Hull

/-! Paper D. Global supporting lines and explicit registration with Paper C. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Scaffold
open Crystal

def support (s g : ℝ) (i : Fin 6) (x : XY) := det (edge s g i) (x - H s g i)

/- Every nonincident vertex lies strictly on the left of every directed edge. -/
set_option maxHeartbeats 4000000 in
theorem strict_sides {s g : ℝ} (hs : 0 < s) (hg : 0 < g)
    (i j : Fin 6) (hne : j ≠ i) (hn : j ≠ i+1) :
    0 < support s g i (H s g j) := by
  fin_cases i <;> fin_cases j
  all_goals try exact (hne (by decide)).elim
  all_goals try exact (hn (by decide)).elim
  all_goals norm_num [support,H,edge,det,radius]
  all_goals ring_nf
  all_goals rw [← sub_pos]
  all_goals ring_nf
  all_goals positivity

theorem support_eq {s g : ℝ} (hs : 0 < s) (hg : 0 < g) (i j : Fin 6) :
    support s g i (H s g j) = 0 ↔ j = i ∨ j = i+1 := by
  constructor
  · intro h
    by_contra! hh
    exact (strict_sides hs hg i j hh.1 hh.2).ne' h
  · rintro (rfl | rfl) <;> simp [support,edge,det,mul_comm]

theorem supports_hull {s g : ℝ} (hs : 0 < s) (hg : 0 < g) (i : Fin 6) :
    convexHull ℝ (Set.range (H s g)) ⊆ {x | 0 ≤ support s g i x} := by
  apply convexHull_min
  · rintro _ ⟨j,rfl⟩
    change 0 ≤ support s g i (H s g j)
    by_cases h : j = i ∨ j = i+1
    · exact ((support_eq hs hg _ _).mpr h).ge
    · push Not at h
      exact (strict_sides hs hg i j h.1 h.2).le
  · intro x hx y hy a b ha hb hab
    change 0 ≤ support s g i x at hx
    change 0 ≤ support s g i y at hy
    change 0 ≤ support s g i (a • x + b • y)
    have eq : support s g i (a • x + b • y) =
        a * support s g i x + b * support s g i y := by
      simp only [support,det,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
        Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      linear_combination ((edge s g i).1 * (H s g i).2 -
        (edge s g i).2 * (H s g i).1) * hab
    rw [eq]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

def vertical (p : ℝ) (i : Fin 3) (u z : ℝ) : Shell.Point :=
  ![(p,u,z),(-p/2-Real.sqrt 3*u/2,Real.sqrt 3*p/2-u/2,z),
    (-p/2+Real.sqrt 3*u/2,-Real.sqrt 3*p/2-u/2,z)] i

def register (x : Shell.Point) : Shell.Point :=
  (Real.sqrt 3*x.1/2-x.2.1/2,x.1/2+Real.sqrt 3*x.2.1/2+Real.sqrt 3/6,x.2.2)

theorem rigid (x y : Shell.Point) :
    Shell.distanceSq (register x) (register y) = Shell.distanceSq x y := by
  simp only [register,Shell.distanceSq]
  ring_nf
  rw [sqrt_three_sq]
  ring

theorem paperC (i : Fin 3) (u z : ℝ) :
    register (vertical (Real.sqrt 3/6) i u z) = Shell.panel (i+2) u z := by
  fin_cases i <;> apply Prod.ext
  all_goals try apply Prod.ext
  all_goals norm_num [register,vertical,Shell.panel]
  all_goals ring_nf
  all_goals simp only [show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, sqrt_three_sq],
      sqrt_three_sq]
  all_goals ring

def top (s g : ℝ) (j : Fin 6) :=
  let i : Fin 3 := ⟨j.val/2, by omega⟩
  let x := vertical (radius s g) i (if j.val%2 = 0 then -s/2 else s/2) (1/2)
  (x.1,x.2.1)

theorem endpoints (s g : ℝ) (j : Fin 6) : top s g j = H s g j := by
  fin_cases j <;> apply Prod.ext <;> norm_num [top,vertical,H,radius] <;>
    ring_nf <;> rw [sqrt_three_sq] <;> ring

theorem host_gap :
    let s := Shell.side
    let g := gap s (Real.sqrt 3/6)
    radius s g = Real.sqrt 3/6 ∧ g/s = 1/Real.sqrt 2 ∧ ¬EqualSides s g := by
  intro s g
  obtain ⟨he,hg,hn⟩ := width_one
  have hs : 0 < s := Shell.side_bounds.1
  refine ⟨?_, ?_, ?_⟩
  · unfold radius g gap
    linear_combination Real.sqrt 3 / 18 * sqrt_three_sq
  · rw [div_eq_div_iff hs.ne' (by positivity),one_mul]
    exact he
  · exact mt (equilateral_iff hs hg).mp hn

end TriOctagon.Scaffold
