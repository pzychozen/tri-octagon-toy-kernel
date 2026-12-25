module

public import TriOctagon.Overlap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Turning capture. Strict annulus and angular admission

The complex multiplier only selects a reference ray. After taking the
ordinary angle in its open right half-plane, undo its angle in ℝ.
This certificate concerns any state satisfying the terminal inequalities.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.StrictCone

open Native Bearings
open scoped Real

def m : ℂ := ⟨987395,-158274⟩

def inside (x : State 3) : Prop :=
  ∀ i, (9/10:ℝ)^2 < ‖x i‖^2 ∧ ‖x i‖^2 < (11/10:ℝ)^2 ∧
    8*|(m*x i).im| < (m*x i).re

def θ (z : ℂ) : ℝ := (m*z).arg - m.arg

theorem m_ne_zero : m ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  norm_num [m] at he

theorem argument {w : ℂ} (hw : 8*|w.im| < w.re) :
    |w.arg| < Real.arctan (1/8) := by
  have hp : 0 < w.re := by linarith [abs_nonneg w.im]
  have hq : |w.im/w.re| < 1/8 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
    linarith
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have he : Real.arctan (w.im/w.re) = w.arg := by
    rw [← Complex.tan_arg,Real.arctan_tan hh.1 hh.2]
  rw [← he, abs_lt,← Real.arctan_neg,Real.arctan_lt_arctan_iff,Real.arctan_lt_arctan_iff]
  exact abs_lt.mp hq

theorem lifted (z : ℂ) : Lifted z (θ z) := by
  have hr : rotor m.arg * rotor (θ z) = rotor (m*z).arg := by
    rw [rotor,rotor,rotor,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      θ,add_sub_cancel]
  unfold Lifted
  apply mul_left_cancel₀ m_ne_zero
  calc
    m*z = ((‖m*z‖ : ℝ):ℂ)*rotor (m*z).arg := (Complex.norm_mul_exp_arg_mul_I _).symm
    _ = ((‖m‖:ℂ)*rotor m.arg)*((‖z‖:ℂ)*rotor (θ z)) := by
      rw [norm_mul,Complex.ofReal_mul,← hr]
      ring
    _ = _ := by rw [rotor,Complex.norm_mul_exp_arg_mul_I]

variable {x : State 3}

theorem annulus (hx : inside x) (i : ZMod 3) :
    9/10 < ‖x i‖ ∧ ‖x i‖ < 11/10 := by
  obtain ⟨h₁,h₂,_⟩ := hx i
  constructor <;> nlinarith [norm_nonneg (x i)]

theorem lift (hx : inside x) (i : ZMod 3) :
    Lifted (x i) (θ (x i)) ∧ |θ (x i) + m.arg| < Real.arctan (1/8) := by
  refine ⟨lifted _,?_⟩
  rw [θ,sub_add_cancel]
  exact argument (hx i).2.2

theorem span (hx : inside x) (i j : ZMod 3) :
    |θ (x i) - θ (x j)| < 2*Real.arctan (1/8) := by
  have hi := abs_lt.mp (lift hx i).2
  have hj := abs_lt.mp (lift hx j).2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem width (hx : inside x) (i j : ZMod 3) : |θ (x i) - θ (x j)| < 1/4 :=
  (span hx i j).trans (by linarith [Real.arctan_lt_self (by norm_num : (0:ℝ) < 1/8)])

theorem admitted (hx : inside x) : Admitted x := by
  refine ⟨-m.arg-1/8,fun i => ?_⟩
  obtain ⟨h₁,h₂⟩ := annulus hx i
  obtain ⟨hl,hθ⟩ := lift hx i
  have hh := abs_lt.mp (hθ.trans (Real.arctan_lt_self (by norm_num)))
  exact ⟨h₁.le,h₂.le,θ (x i),⟨by linarith,by linarith [Real.pi_gt_three]⟩,hl⟩

theorem isOpen_inside : IsOpen {x | inside x} := by
  simp only [inside,Set.ofPred_forall,Set.ofPred_and]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter
    ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))

end TriOctagon.StrictCone
