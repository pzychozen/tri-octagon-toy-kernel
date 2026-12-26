module

public import TriOctagon.Shell
public import TriOctagon.ReturnPath

/-!
Anchor the observer path to the six specific welded triples used in
web/return-flow.js. The triangle centers here are arithmetic centroids.
This embedding adds no material face to the folded shell.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnPorts
open Boundary Real ReturnPath

def g := √2 * √3 / 6
def r := (√2 / 2 + 1/2) / 3

theorem gap_radius : g = 1 / √6 := by
  rw [eq_div_iff (by positivity : (√6 : ℝ) ≠ 0)]
  have h : √2 * √3 = √6 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  unfold g
  rw [h]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

theorem gap_height : r = (1 / √2 + 1/2)/3 := by
  have h : √2/2 = 1/√2 := by
    rw [eq_div_iff (by positivity : (√2 : ℝ) ≠ 0)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [r,h]

def center (a b c : ℕ) : Point :=
  let A := Shell.welded a
  let B := Shell.welded b
  let C := Shell.welded c
  ⟨(A.1+B.1+C.1)/3, (A.2.1+B.2.1+C.2.1)/3-√3/6, (A.2.2+B.2.2+C.2.2)/3⟩

def port (up : Bool) (j : ℤ) : Point :=
  if up then
    if j = 0 then center 7 6 16 else if j = 1 then center 4 5 13 else center 11 12 17
  else
    if j = 0 then center 0 1 15 else if j = 1 then center 3 2 8 else center 10 9 14

def sign (up : Bool) : ℝ := if up then 1 else -1

theorem opposite (up : Bool) : sign (!up) = -sign up := by
  cases up <;> norm_num [sign]

theorem first (z : ℝ) : cylindrical (az 0) g z = ⟨0,g,z⟩ := by
  simp [cylindrical,az]

theorem second (z : ℝ) : cylindrical (az 1) g z = ⟨-√2/4,-g/2,z⟩ := by
  have h : az 1 = π + π/6 := by unfold az; push_cast; ring
  rw [h]
  simp only [cylindrical,cos_add,sin_add,cos_pi,sin_pi,cos_pi_div_six,sin_pi_div_six]
  unfold g
  congr 1
  · linear_combination (-√2 / 12) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

theorem third (z : ℝ) : cylindrical (az 2) g z = ⟨√2/4,-g/2,z⟩ := by
  have h : az 2 = 2*π - π/6 := by unfold az; push_cast; ring
  rw [h]
  simp only [cylindrical,cos_sub,sin_sub,cos_two_pi,sin_two_pi,cos_pi_div_six,sin_pi_div_six]
  unfold g
  congr 1
  · linear_combination (√2 / 12) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  · ring

set_option maxHeartbeats 1600000 in
theorem centroids (up : Bool) {j : ℤ} (hj : 0 ≤ j) (hi : j < 3) :
    cylindrical (az j) g (sign up*r) = port up j := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with h|h|h <;> subst j <;> cases up <;>
    first | rw [first] | rw [second] | rw [third]
  all_goals
    norm_num [port,center,Shell.welded,Shell.column,Shell.depth,Shell.elevation,
      Shell.code,Shell.codes,List.getD,Shell.side,g,r,sign]
    ring_nf
    simp

theorem departure (up : Bool) (j spin : ℤ) :
    path j spin g (2*g) r (sign up) 0 = port up (j%3) := by
  rw [launch,mod_three]
  exact centroids up (by omega) (by omega)

theorem destination (up : Bool) (j spin : ℤ) :
    path j spin g (2*g) r (sign up) 1 = port (!up) ((j+spin)%3) := by
  rw [arrival, ← opposite]
  exact centroids (!up) (by omega) (by omega)

end TriOctagon.ReturnPorts
