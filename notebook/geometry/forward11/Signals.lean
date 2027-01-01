import Cadence
import Detector

noncomputable section
open Real TriOctagon.Native
set_option autoImplicit false
namespace Beat

theorem margin_pos : 0 < 2 - √2 := by
  have s : (√(2:ℝ))^2 = 2 := sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (√2-2)]

-- Comparing two trials, even with completely different third phases.
theorem discriminate (k : ℕ) (v w : State 3) (l : ℝ) (hl : 0 < l)
    (i j : ℤ)
    (a : 3*((v 0).arg-(v 1).arg) = 3 * beat 1 (2*k+1) + i * (2*π))
    (b : 3*((w 0).arg-(w 1).arg) = 3 * beat 7 (2*k+1) + j * (2*π)) :
    (kick l v 1 - kick l v 0) * (kick l w 1 - kick l w 0) < 0 := by
  have h := odd_third k
  have u := measured_margin v l hl (by rw [a, cos_add_int_mul_two_pi]; exact h.1)
  have t := measured_margin w l hl (by rw [b, cos_add_int_mul_two_pi]; exact h.2.1)
  rw [a, sin_add_int_mul_two_pi] at u
  rw [b, sin_add_int_mul_two_pi] at t
  have q := opposite_third (2*k+1)
  push_cast at q
  rw [q] at t
  have e := mul_pos (lt_of_lt_of_le (mul_pos hl margin_pos) u)
    (lt_of_lt_of_le (mul_pos hl margin_pos) t)
  rw [mul_mul_mul_comm, mul_neg, ← pow_two, h.2.2] at e
  linarith

theorem kick_limit (v : State 3) (l : ℝ) (hl : 0 < l) (hu : l < 1/2)
    (i : ZMod 3) : |kick l v i| < π/2 := by
  have a : |pair (v i) (v (i-1))| ≤ 1 := abs_sin_le_one _
  have b : |pair (v i) (v (i+1))| ≤ 1 := abs_sin_le_one _
  have t := le_trans (abs_add_le _ _) (add_le_add a b)
  rw [kick, abs_mul, abs_of_pos hl]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left t hl.le)
  linarith [pi_gt_three]

/-- Sharp distance between the two real kick differences at an odd sample. -/
theorem two_trial_distance (k : ℕ) (v w : State 3) (l : ℝ) (hl : 0 < l)
    (i j : ℤ)
    (a : 3*((v 0).arg-(v 1).arg) = 3 * beat 1 (2*k+1) + i * (2*π))
    (b : 3*((w 0).arg-(w 1).arg) = 3 * beat 7 (2*k+1) + j * (2*π)) :
    2 * l * (2 - √2) ≤ |(kick l v 1 - kick l v 0) - (kick l w 1 - kick l w 0)| := by
  have h := odd_third k
  have u := measured_margin v l hl (by rw [a, cos_add_int_mul_two_pi]; exact h.1)
  have t := measured_margin w l hl (by rw [b, cos_add_int_mul_two_pi]; exact h.2.1)
  rw [a, sin_add_int_mul_two_pi] at u
  rw [b, sin_add_int_mul_two_pi] at t
  have q := opposite_third (2*k+1)
  push_cast at q
  rw [q] at t
  have e := h.2.2
  rcases sq_eq_one_iff.mp e with pos|neg
  · rw [pos] at u t
    exact le_trans (by linarith only [u,t]) (le_abs_self _)
  · rw [neg] at u t
    exact le_trans (by linarith only [u,t]) (neg_le_abs _)

/-- Opposite quarter phases attain the two edges with suitable third phases. -/
theorem nearest_edges :
    response (π/2) (π/4 + π) = 2 - √2 ∧
    response (-(π/2)) (-(π/4 + π)) = -(2 - √2) := by
  have h : response (π/2) (π/4 + π) = 2 - √2 := by
    unfold response
    rw [sin_pi_div_two, sin_add_pi, show π/4 + π - π/2 = π - π/4 by ring,
      sin_pi_sub, sin_pi_div_four]
    ring
  refine ⟨h, ?_⟩
  rw [← h]
  unfold response
  rw [show -(π/4 + π) - -(π/2) = -(π/4 + π - π/2) by ring, sin_neg, sin_neg, sin_neg]
  ring

end Beat
