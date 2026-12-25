module

public import TriOctagon.ZSeed

/-! Five readings on the fixed six-step half-turn, including the initial reading. -/
@[expose] public section
namespace TriOctagon.ZClock
open Boxes Enclose ZInterval Turning ZSeed ZStep Native Real

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

def chain : ℕ → V
  | 0 => initial
  | n+1 => nextRow (chain n)

theorem guards (i : Fin 4) : safe (chain i) := by fin_cases i <;> decide +kernel

theorem covers_chain {e g l : ℝ} {k : Wells 3} (p : Config e g l k)
    {q : State 3} (hq : Near q) {n : ℕ} (hn : n ≤ 4) :
    Covers (unpack (chain n)) ((step e g l k)^[n] q) := by
  induction n with
  | zero => exact start hq
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact full_step p (ih (by omega)) (guards ⟨n,hn⟩)

noncomputable def angle (i : Fin 5) : ℝ := i.val * π / 6
noncomputable def harmonic (i : Fin 5) := cos (3*(angle i - 0.244))
def carrier (i : Fin 5) : Box := ![ctB,stB,neg ctB,neg stB,ctB] i
def halfB := over (int 1) 2
def slopeB := over sqrtThreeB 2
def dx (i : Fin 5) : Box := ![int 1,slopeB,halfB,int 0,neg halfB] i
def dy (i : Fin 5) : Box := ![int 0,halfB,slopeB,int 1,slopeB] i

theorem clock (i : Fin 5) : In (carrier i) (harmonic i) := by
  unfold harmonic
  fin_cases i
  · erw [show 3 * (angle 0 - 0.244) = -0.732 by norm_num [angle], cos_neg]
    exact ct_bound
  · erw [show 3 * (angle 1 - 0.244) = π/2 - 0.732 by norm_num [angle]; ring, cos_pi_div_two_sub]
    exact st_bound
  · erw [show 3 * (angle 2 - 0.244) = π - 0.732 by norm_num [angle]; ring, cos_pi_sub]
    exact negative ct_bound
  · erw [show 3 * (angle 3 - 0.244) = π/2 - 0.732 + π by norm_num [angle]; ring,
      cos_add_pi,cos_pi_div_two_sub]
    exact negative st_bound
  · erw [show 3 * (angle 4 - 0.244) = 2*π - 0.732 by norm_num [angle]; ring, cos_two_pi_sub]
    exact ct_bound

theorem directions (i : Fin 5) :
    In (dx i) (cos (angle i)) ∧ In (dy i) (sin (angle i)) := by
  have hz : In (int 0) 0 := by simpa using exactInt 0
  have ho : In (int 1) 1 := by simpa using exactInt 1
  have hh : In halfB (1/2) := by norm_num [In,halfB,int,over,S]
  have hs : In slopeB (√3/2) := by
    simpa [slopeB,sqrtThree] using sqrtThree_bound.div (show (0:ℤ) < 2 by decide)
  fin_cases i
  · erw [show angle 0 = 0 by norm_num [angle], cos_zero,sin_zero]
    exact ⟨ho,hz⟩
  · erw [show angle 1 = π/6 by norm_num [angle],cos_pi_div_six,sin_pi_div_six]
    exact ⟨hs,hh⟩
  · erw [show angle 2 = π/3 by norm_num [angle]; ring,cos_pi_div_three,sin_pi_div_three]
    exact ⟨hh,hs⟩
  · erw [show angle 3 = π/2 by norm_num [angle]; ring,cos_pi_div_two,sin_pi_div_two]
    exact ⟨hz,ho⟩
  · erw [show angle 4 = π - π/3 by norm_num [angle]; ring,cos_pi_sub,sin_pi_sub,
      cos_pi_div_three,sin_pi_div_three]
    exact ⟨negative hh,hs⟩

end TriOctagon.ZClock
