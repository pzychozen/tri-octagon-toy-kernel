module

public import TriOctagon.BalancedShare
public import TriOctagon.ReturnIdentity

/-!
NGI 19 and 20 readouts. The isolated graph identity does not impose any
phase dynamics on a full trajectory. Relative phase needs two signals.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ObserverCue
open Native BalancedShare
open scoped ComplexConjugate

def overlap (x y : State 3) : ℂ :=
  y 0 * conj (x 0) + y 1 * conj (x 1) + y 2 * conj (x 2)

def cue (c : ℝ) := (2*c - 1)^2

theorem odd_inner (x : State 3) (k : ℕ) :
    overlap x ((graph (2/3))^[2*k+1] x) =
      (2 * (common x : ℂ) / 3 - (energy x : ℂ)) := by
  simp only [overlap, ReturnIdentity.odd_transit, common, energy, Graph.mean,
    Complex.ofReal_add, ← Complex.mul_conj, Graph.total, map_add]
  ring

theorem odd_score (x : State 3) (unit : energy x = 1) (k : ℕ) :
    Complex.normSq (overlap x ((graph (2/3))^[2*k+1] x)) = cue (share x) := by
  rw [odd_inner, unit, share, unit]
  simp only [mul_one, cue]
  have h : 2 * (common x : ℂ) / 3 - ((1 : ℝ) : ℂ) =
      ((2 * (common x / 3) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.normSq_ofReal]
  ring

theorem even_score (x : State 3) (unit : energy x = 1) (k : ℕ) :
    Complex.normSq (overlap x ((graph (2/3))^[2*k] x)) = 1 := by
  rw [ReturnIdentity.even_transit]
  have h : overlap x x = (energy x : ℂ) := by
    simp only [overlap, energy, Complex.ofReal_add, Complex.mul_conj]
  rw [h, unit]
  simp

theorem indistinguishable (c d : ℝ) : cue c = cue d ↔ c = d ∨ c + d = 1 := by
  unfold cue
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith

/-- The scalar graph forecast supplied by the orthogonal mode decomposition,
    with r the accumulated transverse multiplier. -/
def forecast (c r : ℝ) := (c+r*(1-c))^2 / (c+r^2*(1-c))

theorem half_turn (c : ℝ) : forecast c (-1) = cue c := by
  unfold forecast cue
  rw [show c + (-1:ℝ)^2*(1-c) = 1 by ring]
  ring

theorem forecast_disagrees :
    let r := (1 - 3 * (0.6625:ℝ)) ^ 15
    (cue 0.0024 ≥ 0.99 ∧ forecast 0.0024 r < 0.99) ∧
    (cue 0.9972 < 0.99 ∧ forecast 0.9972 r ≥ 0.99) := by
  norm_num [forecast,cue]

def crossSum (a b : ℂ) := a * conj b

theorem two_turns (a b u v : ℂ) :
    crossSum (u*a) (v*b) = (u*conj v) * crossSum a b := by
  rw [crossSum, crossSum, map_mul]
  ring

theorem common_turn (a b u : ℂ) (h : ‖u‖ = 1) :
    crossSum (u*a) (u*b) = crossSum a b := by
  rw [two_turns, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

theorem relative_readout (a b u : ℂ) (h : ‖u‖ = 1) :
    (crossSum (u*a) (u*b)).arg = (crossSum a b).arg := by
  rw [common_turn a b u h]

theorem opposed_quarters (a b : ℂ) :
    crossSum (Complex.I*a) (-Complex.I*b) = -crossSum a b := by
  rw [two_turns, map_neg, Complex.conj_I, neg_neg, Complex.I_mul_I, neg_one_mul]

theorem mirror_prepared (a : ℂ) : crossSum a (conj a) = a^2 := by
  simp [crossSum, sq]

theorem mirror_ambiguity (a b : ℂ) :
    crossSum a (conj a) = crossSum b (conj b) ↔ a = b ∨ a = -b := by
  rw [mirror_prepared, mirror_prepared, sq_eq_sq_iff_eq_or_eq_neg]

end TriOctagon.ObserverCue
