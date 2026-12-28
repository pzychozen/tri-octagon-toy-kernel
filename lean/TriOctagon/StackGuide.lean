module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The single kick in the Lab stack displacement law. The velocity increment
multiplies this scalar on the active interval. At the two endpoints the
implementation skips the kick, in agreement with the formula here.
The bound is on the continuous profile for one kick. Sampled points need
not attain the maximum and multiple displacements can add.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.StackGuide

/-- Scalar multiplier at age a for a kick of lifetime H. -/
def weight (H a : ℝ) : ℝ := a * (1 - a / H) ^ 2

theorem endpoints {H : ℝ} (h : 0 < H) :
    weight H 0 = 0 ∧ weight H H = 0 := by
  simp [weight, h.ne']

/-- The return to the guide has a double zero in the time remaining. -/
theorem remaining {H : ℝ} (h : 0 < H) (d : ℝ) :
    weight H (H - d) = (H - d) * d ^ 2 / H ^ 2 := by
  unfold weight
  field_simp
  ring

/-- Exact gap below the maximum. -/
theorem deficit {H : ℝ} (h : 0 < H) (a : ℝ) :
    4 * H / 27 - weight H a = (3*a - H)^2 * (4*H - 3*a) / (27*H^2) := by
  unfold weight
  field_simp
  ring

theorem envelope {H a : ℝ} (h : 0 < H) (ha : 0 ≤ a) (hb : a ≤ H) :
    0 ≤ weight H a ∧ weight H a ≤ 4 * H / 27 := by
  constructor
  · unfold weight
    positivity
  · apply sub_nonneg.mp
    rw [deficit h]
    have : 0 < 4*H - 3*a := by linarith
    positivity

/-- A kick reaches its largest scalar displacement one third of the way through. -/
theorem peak_iff {H a : ℝ} (h : 0 < H) (hb : a ≤ H) :
    weight H a = 4 * H / 27 ↔ a = H / 3 := by
  constructor
  · intro he
    by_contra hn
    have pos : 0 < (3*a - H)^2 := sq_pos_of_ne_zero (by intro e; apply hn; linarith)
    have pf : 0 < 4*H - 3*a := by linarith
    have gt : 0 < 4*H/27 - weight H a := by
      rw [deficit h]
      exact div_pos (mul_pos pos pf) (by positivity)
    linarith
  · rintro rfl
    have e := deficit h (H / 3)
    rw [show 3*(H/3) - H = 0 by ring] at e
    exact (sub_eq_zero.mp (by simpa using e : 4*H/27 - weight H (H/3) = 0)).symm

/-- The Lab clips H to at most 3.5 ticks. -/
theorem duration_cap {H a : ℝ} (h : 0 < H) (cap : H ≤ 7 / 2)
    (ha : 0 ≤ a) (hb : a ≤ H) : weight H a ≤ 14 / 27 := by
  linarith [(envelope h ha hb).2]

end TriOctagon.StackGuide
