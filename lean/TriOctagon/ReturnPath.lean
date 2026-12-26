module

public import TriOctagon.Boundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
The three legs of the observer in web/return-flow.js. Integer spin
counts 120° steps over a half meridian. The side is ±1. The gate test
at the destination is a separate condition.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnPath
open Boundary Real

def az (j : ℤ) := π/2 + (j:ℝ)*(2*π/3)

def cylindrical (a ρ z : ℝ) : Point := ⟨ρ*cos a,ρ*sin a,z⟩

def leg (j : ℤ) (g R r side v : ℝ) :=
  cylindrical (az j) (g + v*(R-g)) (side*r)

def sweep (j spin : ℤ) (q : ℝ) := az j + (spin:ℝ)*(2*π/3)*q
def arc (j spin : ℤ) (R r side q : ℝ) :=
  cylindrical (sweep j spin q) (R+r*sin (π*q)) (side*r*cos (π*q))

def fraction (u : ℝ) := max 0 (min 1 ((u-1/10)/(4/5)))
def bridge (u : ℝ) := min 1 (max 0 (min u (1-u)*10))

def path (j spin : ℤ) (g R r side u : ℝ) :=
  let q := fraction u
  cylindrical (sweep j spin q) (bridge u*(R-g)+g+r*sin (π*q)) (side*r*cos (π*q))

def radius (p : Point) := √(p.x^2+p.y^2)
def torus (R r : ℝ) (p : Point) := (radius p-R)^2+p.z^2 = r^2

theorem radius_formula (a ρ z : ℝ) (h : 0 ≤ ρ) :
    radius (cylindrical a ρ z) = ρ := by
  have e : (ρ*cos a)^2+(ρ*sin a)^2 = ρ^2 := by
    linear_combination (ρ^2)*sin_sq_add_cos_sq a
  simp only [radius,cylindrical,e,Real.sqrt_sq h]

theorem on_torus (j spin : ℤ) {R r side q : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hs : side^2 = 1) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    torus R r (arc j spin R r side q) := by
  have t := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h0)
    (show π*q ≤ π by nlinarith [pi_pos])
  unfold torus arc
  rw [radius_formula _ _ _ (by positivity)]
  simp only [cylindrical,add_sub_cancel_left]
  linear_combination (r*cos (π*q))^2 * hs + r^2 * sin_sq_add_cos_sq (π*q)

theorem sweep_end (j spin : ℤ) : sweep j spin 1 = az (j+spin) := by
  unfold sweep az
  push_cast
  ring

theorem mod_three (j : ℤ) (ρ z : ℝ) :
    cylindrical (az j) ρ z = cylindrical (az (j%3)) ρ z := by
  have e : (j:ℝ) = ((j%3:ℤ):ℝ)+3*((j/3:ℤ):ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv j 3).symm
  have h : az j = az (j%3) + ((j/3:ℤ):ℝ)*(2*π) := by
    unfold az
    linear_combination (2*π/3)*e
  rw [h]
  simp only [cylindrical,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

theorem start_crown (j spin : ℤ) (g R r side : ℝ) :
    arc j spin R r side 0 = leg j g R r side 1 := by
  simp [arc,sweep,leg]

theorem end_crown (j spin : ℤ) (g R r side : ℝ) :
    arc j spin R r side 1 = leg ((j+spin)%3) g R r (-side) 1 := by
  simp [arc,sweep_end,leg]
  exact mod_three _ _ _

theorem outward (j spin : ℤ) (g R r side : ℝ) {u : ℝ} (a : 0 ≤ u) (b : u ≤ 1/10) :
    path j spin g R r side u = leg j g R r side (u*10) := by
  have q : fraction u = 0 := by
    unfold fraction
    exact max_eq_left (min_le_of_right_le (by linarith))
  have v : bridge u = u*10 := by
    unfold bridge
    rw [min_eq_left (by linarith : u ≤ 1-u),max_eq_right (by linarith),min_eq_right (by linarith)]
  simp [path,q,v,sweep,leg,add_comm]

theorem middle (j spin : ℤ) (g R r side : ℝ) {u : ℝ} (a : 1/10 ≤ u) (b : u ≤ 9/10) :
    path j spin g R r side u = arc j spin R r side ((u-1/10)/(4/5)) := by
  have q : fraction u = (u-1/10)/(4/5) := by
    unfold fraction
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
  have v : bridge u = 1 := by
    unfold bridge
    apply min_eq_left
    apply le_max_of_le_right
    have : 1/10 ≤ min u (1-u) := le_min a (by linarith)
    linarith
  simp [path,q,v,arc]

theorem inward (j spin : ℤ) (g R r side : ℝ) {u : ℝ} (a : 9/10 ≤ u) (b : u ≤ 1) :
    path j spin g R r side u = leg ((j+spin)%3) g R r (-side) ((1-u)*10) := by
  have q : fraction u = 1 := by
    unfold fraction
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
  have v : bridge u = (1-u)*10 := by
    unfold bridge
    rw [min_eq_right (by linarith : 1-u ≤ u),max_eq_right (by linarith),min_eq_right (by linarith)]
  simp [path,q,v,sweep_end,leg,add_comm]
  exact mod_three _ _ _

theorem launch (j spin : ℤ) (g R r side : ℝ) :
    path j spin g R r side 0 = cylindrical (az j) g (side*r) := by
  rw [outward _ _ _ _ _ _ le_rfl (by norm_num)]
  simp [leg]

theorem arrival (j spin : ℤ) (g R r side : ℝ) :
    path j spin g R r side 1 = cylindrical (az ((j+spin)%3)) g (-side*r) := by
  rw [inward _ _ _ _ _ _ (by norm_num) le_rfl]
  simp [leg]

theorem transit_on_torus (j spin : ℤ) (g : ℝ) {R r side u : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hs : side^2 = 1) (a : 1/10 ≤ u) (b : u ≤ 9/10) :
    torus R r (path j spin g R r side u) := by
  rw [middle _ _ _ _ _ _ a b]
  exact on_torus j spin hR hr hs (by linarith) (by linarith)

theorem outer_equator (j spin : ℤ) (g R r side : ℝ) :
    path j spin g R r side (1/2) =
      cylindrical (az j + (spin:ℝ)*(π/3)) (R+r) 0 := by
  rw [middle _ _ _ _ _ _ (by norm_num) (by norm_num)]
  rw [show ((1:ℝ)/2 - 1/10)/(4/5) = 1/2 by norm_num]
  have ha : sweep j spin (1/2) = az j + (spin:ℝ)*(π/3) := by unfold sweep; ring
  rw [arc,ha,show π*(1/2)=π/2 by ring]
  simp

theorem leg_radius (j : ℤ) (r side : ℝ) {g R v : ℝ} (hg : 0 ≤ g) (hR : g ≤ R)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    g ≤ radius (leg j g R r side v) ∧ radius (leg j g R r side v) ≤ R := by
  have hlo : g ≤ g + v*(R-g) := le_add_of_nonneg_right (mul_nonneg hv (sub_nonneg.mpr hR))
  unfold leg
  rw [radius_formula _ _ _ (hg.trans hlo)]
  exact ⟨hlo,by nlinarith [mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hR)]⟩

end TriOctagon.ReturnPath
