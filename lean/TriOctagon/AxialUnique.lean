module

public import TriOctagon.AxialProgram

/-! Identifiability of the seven AX02 coefficients. Seven nonnegative
parameter choices suffice, using just one area entry and two states. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialProgram
open Native AxialLedger Readouts
open scoped Real

def probeA : Tri := fun i => if i = 0 then 1 else if i = 1 then Complex.I else 0
def probeB : Tri := fun i => if i = 1 then Coherence.phase else 1
def wells : Wells 3 := fun _ => 2

theorem sample_amplitude (w : Fin 7 → ℝ) (ε g : ℝ) :
    dot w (terms ε g 0 wells probeA 0 1) =
      2*ε*w 0 - 4*g*w 1 + ε^2*w 2 - 4*ε*g*w 3 + 3*g^2*w 4 := by
  have ha (x : Tri) : angle 0 x 0 1 = 0 := by simp [angle,kick]
  simp [dot,terms,Fin.sum_univ_succ,L_left,L_right,right,left,diag_right,diag_left,ha,
    D,wells,A,area,probeA,show (0:Site)-1 = 2 by decide,show (1:Site)+1 = 2 by decide,
    show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
  ring

theorem sample_phase (w : Fin 7 → ℝ) (l : ℝ) :
    dot w (terms 0 0 l wells probeB 0 1) =
      w 5 * ((Real.cos (-3*l) - 1)/2) + w 6 * (Real.sqrt 3/2 * Real.sin (-3*l)) := by
  have hv : pre 0 0 wells probeB = probeB := by funext i; simp [pre]
  have ha : angle l probeB 0 1 = -3*l := by
    simp [angle,kick,pair,probeB,show (0:Site)-1 = 2 by decide,show (1:Site)+1 = 2 by decide,
      show (2:Site) ≠ 1 by decide, Coherence.phase_arg,
      show 3*(π/6) = π/2 by ring, show 3*-(π/6) = -(π/2) by ring]
    ring
  have hu : A probeB 0 1 = 1/2 := by
    simp [A,area,probeB]
    rw [Coherence.phase,Coherence.cis,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_six]
    ring
  have hs : S probeB 0 1 = Real.sqrt 3/2 := by
    simp [S,probeB]
    rw [Coherence.phase,Coherence.cis,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_six]
  simp [dot,terms,Fin.sum_univ_succ,hv,ha,hu,hs]
  left
  ring

def fits (w : Fin 7 → ℝ) (ε g l : ℝ) (x : Tri) :=
  A x 0 1 + dot w (terms ε g l wells x 0 1) = A (step ε g l wells x) 0 1

theorem identify (w : Fin 7 → ℝ)
    (h₁ : fits w 1 0 0 probeA) (h₂ : fits w 2 0 0 probeA)
    (h₃ : fits w 0 1 0 probeA) (h₄ : fits w 0 2 0 probeA)
    (h₅ : fits w 1 1 0 probeA) (h₆ : fits w 0 0 (π/3) probeB)
    (h₇ : fits w 0 0 (π/6) probeB) :
    w = 1 := by
  have test {ε g l : ℝ} {x : Tri} (h : fits w ε g l x) :
      dot w (terms ε g l wells x 0 1) = dot 1 (terms ε g l wells x 0 1) :=
    add_left_cancel (h.trans (predict ε g l wells x 0 1).symm)
  have a := test h₁
  have b := test h₂
  have c := test h₃
  have d := test h₄
  have e := test h₅
  have f := test h₆
  have g := test h₇
  simp only [sample_amplitude,Pi.one_apply] at a b c d e
  simp only [sample_phase,Pi.one_apply, show -3*(π/3) = -π by ring,
    show -3*(π/6) = -(π/2) by ring,Real.cos_neg,Real.sin_neg,Real.cos_pi,Real.sin_pi,
    Real.cos_pi_div_two,Real.sin_pi_div_two] at f g
  have hw : w 5 = 1 := by linarith only [f]
  have hz : w 6 = 1 := by
    apply mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0)
    rw [hw] at g
    linarith only [g]
  funext t
  have ht : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by revert t; decide
  rw [Pi.one_apply]
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> linarith only [a,b,c,d,e,hw,hz]

theorem unique (w : Fin 7 → ℝ)
    (h : ∀ (ε g l : ℝ) (k : Wells 3) (x : Tri) (i j : Site),
      A x i j + dot w (terms ε g l k x i j) = A (step ε g l k x) i j) :
    w = 1 := by
  apply identify <;> apply h

end TriOctagon.AxialProgram
