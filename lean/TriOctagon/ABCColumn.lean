module

public import TriOctagon.ABCRegular
public import TriOctagon.ABCInvert
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The physical parameter column of the smoothly divided branch chart. -/

@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Set
open Strip (V reflect)
open scoped ContDiff

variable {u : U}

def tangent (u : U) : V := ![0,0,0,val u FlipJet.q₁,val u FlipJet.q₂]

namespace Response

/-- Shift the unscaled fifth correction by one, holding all four
coordinates determining the input point fixed. -/
def direction : V := ![0,0,0,0,(units 4)⁻¹]

theorem ν_shift (x : V) (t : ℝ) : ν (x+t • direction) = ν x + t := by
  have hp := units_pos 4
  norm_num [ν,unscale,direction]
  field_simp

theorem arc_shift (u : U) (a : ℝ) (x : V) (t : ℝ) :
    arcAt u a (x+t • direction) = arcAt u a x := by
  funext i
  fin_cases i <;> norm_num [arcAt,unscale,direction]

theorem real_shift (x : V) (t : ℝ) : realPart (x+t • direction) = realPart x := by
  funext i
  unfold realPart StripGraph.coord
  split_ifs <;> norm_num [unscale,direction]

theorem limit_shift (u : U) (x : V) (t : ℝ) :
    limiting u (x+t • direction) = limiting u x + t • (-slope u • tangent u) := by
  have hν : unscale (x+t • direction) 4 = unscale x 4 + t := ν_shift x t
  have hy : unscale (x+t • direction) 3 = unscale x 3 := by norm_num [unscale,direction]
  funext i
  fin_cases i <;>
    norm_num [limiting,radial,source,real_shift,hν,hy,tangent] <;> ring

theorem arc_neg (u : U) (a : ℝ) (x : V) :
    arcAt u (-a) x = reflect (arcAt u a x) := by
  funext i
  fin_cases i <;> norm_num [arcAt,BranchChart.reflect_coord]

theorem chart_even (u : U) (a : ℝ) (x : V) :
    extended u (-a) x = extended u a x := by
  by_cases ha : a = 0
  · simp [ha]
  funext i
  simp only [extended,ite_eq_right ha,ite_eq_right (neg_ne_zero.mpr ha),
    numeratorAt,arc_neg,neg_sq,BranchChart.equivariant]
  fin_cases i <;> norm_num [power,BranchChart.reflect_coord] <;> ring

def column (u : U) (p : ℝ × V) :=
  deriv (fun t : ℝ => extended u p.1 (p.2 + t • direction)) 0

theorem column_zero (u : U) (x : V) :
    column u (0,x) = -slope u • tangent u := by
  have he : (fun t : ℝ => extended u 0 (x+t • direction)) =
      fun t => limiting u x + t • (-slope u • tangent u) := by
    funext t
    rw [extended_zero,limit_shift]
  change deriv (fun t : ℝ => extended u 0 (x+t • direction)) 0 = _
  rw [he]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (-slope u • tangent u)).const_add
    (limiting u x)).deriv

theorem column_even (u : U) (a : ℝ) (x : V) :
    column u (-a,x) = column u (a,x) := by
  simp only [column,chart_even]

theorem column_deriv {p : ℝ × V}
    (hd : DifferentiableAt ℝ (fun q : ℝ × V => extended u q.1 q.2) p) :
    HasDerivAt (fun t : ℝ => extended u p.1 (p.2+t • direction))
      (fderiv ℝ (fun q : ℝ × V => extended u q.1 q.2) p (0,direction)) 0 := by
  let f (t : ℝ) := (p.1,p.2+t • direction)
  have h : HasDerivAt f (0,direction) 0 := by
    simpa only [f,one_smul] using! (hasDerivAt_const (0:ℝ) p.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const direction).const_add p.2)
  have hp : f 0 = p := by simp [f]
  have hf : DifferentiableAt ℝ (fun q : ℝ × V => extended u q.1 q.2) (f 0) := by rw [hp]; exact hd
  have he := hf.hasFDerivAt.comp_hasDerivAt (f:=f) 0 h
  rw [hp] at he
  exact he

theorem column_smooth
    (hd : ContDiffAt ℝ ∞ (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u)) :
    ContDiffAt ℝ 1 (column u) (0,m2 u) := by
  apply ((hd.fderiv_right (m:=1) (by simp)).clm_apply
    (contDiffAt_const (c:=((0:ℝ),direction)))).congr_of_eventuallyEq
  filter_upwards [(hd.of_le (m:=1) (by simp)).eventually (by simp)] with p hp
  exact (column_deriv (u:=u) (hp.differentiableAt (by simp))).deriv

end Response

end TriOctagon.ABC
