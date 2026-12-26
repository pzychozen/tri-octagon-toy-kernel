module

public import TriOctagon.SpringClock

/-!
NGI 27. The schedule scores, channel and action assignment are premises.
The report certifies an event only if its source is trusted.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.HoldSignal
open SpringClock

-- Identical exogenous innovations include the random coins of a randomized reader.
theorem equal_records {O S : Type} (update : S → O → S) (s : S)
    (a b : List O) (h : a = b) : a.foldl update s = b.foldl update s := by rw [h]

-- Replaying a gate and sender proximity gives exactly the same observation.
theorem replay_residual (v x z a b : ℝ) (h : a = b) :
    residual v x z (velocity v x z a) = residual v x z (velocity v x z b) := by
  rw [h]

-- One active slot, one guard, opposite slot order for the two symbols.
def readBit (a b : ℝ) := decide (|a| < |b|)

theorem slot_margin (a b err : ℝ) (ha : |a| ≤ err) (hb : err < |b|) :
    readBit a b = true ∧ readBit b a = false := by
  simp [readBit, ha.trans_lt hb, not_lt.mpr (ha.trans_lt hb).le]

theorem slot_true (v x z g : ℝ) (hx : x ≠ 0) (hg : g ≠ 0) :
    readBit (residual v x z (velocity v x z 0))
      (residual v x z (velocity v x z g)) = true := by
  have h : residual v x z (velocity v x z g) ≠ 0 := by
    simpa [invisible_iff] using (show ¬ (x = 0 ∨ g = 0) from not_or_intro hx hg)
  simp [readBit, (invisible_iff v x z 0).mpr (Or.inr rfl), abs_pos.mpr h]

-- Fees and gains are measured in points.
def delta (hold retry : ℝ) := retry - hold - 0.03
def mixture (major : ℝ) := (delta 171 173 + 3 * delta major 174) / 4

theorem opposite_values : mixture 174 = 0.47 ∧ mixture 175 = -0.28 := by
  norm_num [mixture, delta]

-- An observer with the same action law in P and Q cannot be optimal in both.
theorem worst_regret (p : ℝ) :
    0.47 * (1-p) ≥ (329:ℝ)/1875 ∨ 0.28*p ≥ (329:ℝ)/1875 := by
  by_cases h : p ≤ 47/75
  · left; linarith
  · right; linarith

theorem equal_regret :
    (0.47:ℝ)*(1-47/75) = 329/1875 ∧ (0.28:ℝ)*(47/75) = 329/1875 := by
  norm_num

-- With equal population priors, w is the posterior probability of Q.
theorem threshold (w : ℝ) :
    0 < (1-w)*mixture 174 + w*mixture 175 ↔ w < 47/75 := by
  rw [opposite_values.1, opposite_values.2]
  constructor <;> intro h <;> linarith

-- The probability of no positive report from n independent Q holds is (1/4)^n.
theorem two_holds : (1/4:ℝ)^2 = 1/16 := by norm_num

-- A perfect P/Q label can improve on always retry by at most .14 per trial under equal priors.
theorem fee_ceiling (p q cost : ℝ) (hp : p ≤ 1) (hq : 0 ≤ q) (hc : cost ≥ 0.14) :
    (0.47*p - 0.28*q)/2 - cost ≤ (0.47-0.28)/2 := by linarith

-- Mean of the two centered trial estimators with a fair independent action coin.
theorem fair_coin (hold retry baseline : ℝ) :
    (2*(retry+0.03-baseline)-0.03 + (-2)*(hold-baseline)-0.03)/2 =
    retry-hold := by ring

end TriOctagon.HoldSignal
