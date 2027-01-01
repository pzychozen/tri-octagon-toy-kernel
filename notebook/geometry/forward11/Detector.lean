import TriOctagon.Native
import Mathlib.Tactic.Linarith

/- The supplied phases must be those of the simultaneous prestage.
   The signed difference in this file is kick B minus kick A. -/
noncomputable section
open Real TriOctagon.Native
set_option autoImplicit false
namespace Beat
def response (d b : ℝ) := 2 * sin d + (sin b - sin (b - d))

theorem kick_identity (v : State 3) (l : ℝ) :
    kick l v 1 - kick l v 0 =
      l * response (3*((v 0).arg-(v 1).arg)) (3*((v 2).arg-(v 1).arg)) := by
  have h : (0 : ZMod 3) - 1 = 2 := by decide
  have i : (1 : ZMod 3) + 1 = 2 := by decide
  simp only [kick, h, i, zero_add, sub_self]
  rw [pair_swap (v 1) (v 0)]
  unfold pair response
  rw [show 3*((v 2).arg-(v 1).arg)-3*((v 0).arg-(v 1).arg) =
    3*((v 2).arg-(v 0).arg) by ring]
  ring

theorem half_trace (d b : ℝ) :
    response d b = 2 * sin d + 2 * sin (d/2) * cos (b-d/2) := by
  unfold response
  rw [sin_sub_sin, show (b-(b-d))/2 = d/2 by ring,
    show (b+(b-d))/2 = b-d/2 by ring]

theorem third_bound (d b : ℝ) :
    (sin b - sin (b-d))^2 ≤ 2 * (1-cos d) := by
  rw [sin_sub_sin, show (b-(b-d))/2 = d/2 by ring, mul_pow]
  have h := sin_sq_eq_half_sub (d/2)
  rw [show 2*(d/2)=d by ring] at h
  have g := mul_le_mul_of_nonneg_left (cos_sq_le_one ((b+(b-d))/2))
    (sq_nonneg (2*sin (d/2)))
  linarith

theorem envelope (d : ℝ) :
    (2*sin d)^2 - (2*sin (d/2))^2 = 2 * (1-cos d) * (1+2*cos d) := by
  have h := sin_sq_eq_half_sub (d/2)
  rw [show 2*(d/2)=d by ring] at h
  nlinarith only [h, sin_sq_add_cos_sq d]

theorem window (d : ℝ) :
    2 * (1-cos d) * (1+2*cos d) > 0 ↔ -(1:ℝ)/2 < cos d ∧ cos d < 1 := by
  constructor
  · intro h
    have h₀ := cos_le_one d
    have h₁ : cos d < 1 := by
      by_contra! q
      rw [le_antisymm h₀ q] at h
      norm_num at h
    refine ⟨?_,h₁⟩
    by_contra! e
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))) h
  · rintro ⟨a,b⟩
    exact mul_pos (by linarith) (by linarith)

theorem sharp_test (d : ℝ) :
    (∀ b, 0 < sin d * response d b) ↔ -(1:ℝ)/2 < cos d ∧ cos d < 1 := by
  constructor
  · intro g
    have a := g (d/2)
    have b := g (π+d/2)
    rw [half_trace, sub_self, cos_zero] at a
    rw [half_trace, add_sub_cancel_right, cos_pi] at b
    have z : 0 < (2*sin d)^2 - (2*sin (d/2))^2 := by
      by_contra! hn
      have f := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (sin d)) hn
      nlinarith only [f, mul_pos a b]
    rw [envelope] at z
    exact (window d).mp z
  · intro g b
    have a := (window d).mpr g
    rw [← envelope] at a
    rw [half_trace]
    have c := mul_le_mul_of_nonneg_left (cos_sq_le_one (b-d/2)) (sq_nonneg (2*sin (d/2)))
    rw [← mul_pow] at c
    nlinarith only [a,c,sq_nonneg (2*sin d + 2*sin (d/2)*cos (b-d/2))]

theorem quarter_margin (d b : ℝ) (h : cos d = 0) :
    2 - √2 ≤ sin d * response d b := by
  have s := sin_sq_add_cos_sq d
  rw [h] at s
  have e := third_bound d b
  rw [h] at e
  have w : (sin d * (sin b - sin (b-d)))^2 ≤ 2 := by
    rw [mul_pow, show sin d ^ 2 = 1 by linarith, one_mul]
    linarith
  have x := (abs_le.mp (sq_le_sq₀ (abs_nonneg (sin d * (sin b - sin (b-d)))) (Real.sqrt_nonneg 2) |>.mp
    (by rw [sq_abs, Real.sq_sqrt (by norm_num)]; exact w))).1
  unfold response
  nlinarith only [x,s]

theorem measured_margin (v : State 3) (l : ℝ) (hl : 0 < l)
    (h : cos (3*((v 0).arg-(v 1).arg)) = 0) :
    l * (2 - √2) ≤ sin (3*((v 0).arg-(v 1).arg)) * (kick l v 1 - kick l v 0) := by
  rw [kick_identity, mul_left_comm (sin _) l]
  exact mul_le_mul_of_nonneg_left (quarter_margin _ _ h) hl.le

end Beat
