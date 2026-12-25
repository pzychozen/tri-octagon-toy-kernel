module

public import TriOctagon.Graph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! Paper F (6)–(8), (22). Real coordinates in the sum-zero plane. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Real
abbrev Site := ZMod 3
abbrev Vec := Native.Wells 3
abbrev Tri := Native.State 3

def k : ℝ := √6/6
theorem ksq : k^2 = 1/6 := by
  unfold k
  rw [div_pow,sq_sqrt (by norm_num)]
  norm_num

def root (φ : ℝ) : Vec := fun i =>
  if i = 0 then √3*cos φ + sin φ
  else if i = 1 then -√3*cos φ + sin φ else -2*sin φ
def q (φ : ℝ) : Vec := fun i => k*root φ i
def s (φ : ℝ) : Vec := fun i => k*((root φ i)^2-2)
def perp (φ : ℝ) := q (φ + π/2)
def sum (v : Vec) := v 0 + v 1 + v 2
def dot (u v : Vec) := u 0*v 0 + u 1*v 1 + u 2*v 2
def spin (u v : Vec) :=
  (u 2-u 1)*v 0 + (u 0-u 2)*v 1 + (u 1-u 0)*v 2

theorem root_cubic (φ : ℝ) (i : Site) : root φ i ^ 3 = 3*root φ i + 2*sin (3*φ) := by
  rw [sin_three_mul]
  have ht := sin_sq_add_cos_sq φ
  have hr := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · simp only [root,ite_true]
    linear_combination (√3*cos φ + 3*sin φ)*cos φ^2*hr + (3*√3*cos φ+9*sin φ)*ht
  · simp only [root,show (1:Site) ≠ 0 by decide,ite_false,ite_true]
    linear_combination (-√3*cos φ + 3*sin φ)*cos φ^2*hr + (-3*√3*cos φ+9*sin φ)*ht
  · simp only [root,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide,ite_false]
    ring

structure Table (u v S : ℝ) : Prop where
  uu : u^2 = 1/3 + k*v
  uv : u*v = k*u + S/3
  vv : v^2 = 1/3 - k*v + 2*k*S*u

theorem table (φ : ℝ) (i : Site) : Table (q φ i) (s φ i) (sin (3*φ)) := by
  have he := root_cubic φ i
  unfold q s
  constructor
  · linear_combination 2*ksq
  · linear_combination k^2*he + 2*sin (3*φ)*ksq
  · linear_combination k^2*(root φ i)*he + 2*ksq

theorem plane (φ : ℝ) : sum (q φ) = 0 ∧ sum (s φ) = 0 ∧ sum (perp φ) = 0 := by
  have hu (t : ℝ) : sum (q t) = 0 := by
    simp only [sum,q,root,show (1:Site) ≠ 0 by decide,show (2:Site) ≠ 0 by decide,
      show (2:Site) ≠ 1 by decide,ite_false,ite_true]
    ring
  refine ⟨hu φ,?_,hu _⟩
  simp only [sum,s,root,show (1:Site) ≠ 0 by decide,show (2:Site) ≠ 0 by decide,
    show (2:Site) ≠ 1 by decide,ite_false,ite_true]
  linear_combination 2*k*cos φ^2*(sq_sqrt (by norm_num : (0:ℝ) ≤ 3)) +
    6*k*(sin_sq_add_cos_sq φ)

theorem spin_perp (φ : ℝ) : spin (q φ) (perp φ) = √3 ∧
    spin (s φ) (perp φ) = √3*sin (3*φ) := by
  have ht := sin_sq_add_cos_sq φ
  have hr := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [perp,spin,q,s,root,show (1:Site) ≠ 0 by decide,show (2:Site) ≠ 0 by decide,
    show (2:Site) ≠ 1 by decide,ite_false,ite_true,sin_add_pi_div_two,cos_add_pi_div_two,sin_three_mul]
  constructor
  · linear_combination 6*√3*k^2*ht + 6*√3*ksq
  · ring_nf
    simp only [ksq]
    ring_nf
    simp only [show √3^3 = 3*√3 by rw [pow_succ,hr]]
    linear_combination 3*√3*sin φ*ht

theorem spin_q (φ : ℝ) : spin (q φ) (q φ) = 0 ∧ spin (s φ) (q φ) = -√3*cos (3*φ) := by
  constructor
  · unfold spin; ring
  have ht := sin_sq_add_cos_sq φ
  have hr := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [spin,q,s,root,show (1:Site) ≠ 0 by decide,show (2:Site) ≠ 0 by decide,
    show (2:Site) ≠ 1 by decide,ite_false,ite_true,cos_three_mul]
  ring_nf
  simp only [ksq]
  ring_nf
  simp only [show √3^3 = 3*√3 by rw [pow_succ,hr]]
  linear_combination 3*√3*cos φ*ht

end TriOctagon.Angular
