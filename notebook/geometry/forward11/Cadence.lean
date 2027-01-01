import Forward11
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section
open Real Forward11
set_option autoImplicit false
namespace Beat

theorem positive_mark (n : ℕ) :
    (co n = 1 ↔ n % 12 = 1) ∧ (counter n = 1 ↔ n % 12 = 7) := by
  unfold co counter
  omega

theorem discrete_minima (n : ℕ) :
    (co n = 11 → 11 ≤ n) ∧ (counter n = 11 → 5 ≤ n) ∧
    (co n = 1 → 1 ≤ n) ∧ (counter n = 1 → 7 ≤ n) ∧
    (0 < n → (co n = 0 ∨ counter n = 0) → 12 ≤ n) := by
  unfold co counter
  omega

theorem axial_alias (n : ℕ) : co n % 6 = counter n % 6 := by
  unfold co counter
  omega

theorem sampling (n : ℕ) :
    (co n = counter n ↔ n % 2 = 0) ∧
    (co n ≠ counter n ↔ co n = (counter n + 6) % 12) := by
  rw [same_step]
  have h : counter n = (7 * (n%12))%12 := by
    unfold counter
    rw [show 4*n+3*n=7*n by omega, Nat.mul_mod]
  have g : n % 2 = n % 12 % 2 := by omega
  rw [h,g]
  have a : ∀ i : Fin 12, ((i.val = (7*i.val)%12 ↔ i.val%2 = 0) ∧
    (i.val ≠ (7*i.val)%12 ↔ i.val = ((7*i.val)%12+6)%12)) := by decide
  exact a ⟨n%12,Nat.mod_lt _ (by decide)⟩

-- A target in (0,12], measured in twelfths. The positive return has target 12.
def reaches (speed target t : ℝ) := ∃ k : ℕ, speed*t = target + 12*k

theorem continuous_first (v a : ℝ) (hv : 0 < v) :
    reaches v a (a/v) ∧ ∀ t, reaches v a t → a/v ≤ t := by
  constructor
  · refine ⟨0,?_⟩
    rw [mul_div_cancel₀ _ hv.ne']
    simp
  · rintro t ⟨k,h⟩
    rw [div_le_iff₀ hv]
    linarith [Nat.cast_nonneg (α := ℝ) k]

theorem individual_return (t : ℝ) :
    ((∃ i : ℕ, t = 3*i) ∧ (∃ j : ℕ, t = 4*j)) ↔ ∃ k : ℕ, t = 12*k := by
  constructor
  · rintro ⟨⟨i,r⟩,⟨j,s⟩⟩
    have h : 3*i=4*j := by exact_mod_cast r.symm.trans s
    have f : i=4*(i/4) := by omega
    refine ⟨i/4,?_⟩
    rw [r]
    exact_mod_cast (show 3*i=12*(i/4) by omega)
  · rintro ⟨k,rfl⟩
    exact ⟨⟨4*k,by push_cast;ring⟩,⟨3*k,by push_cast;ring⟩⟩

-- s=1 corresponds to two forward clocks. s=7 corresponds to opposite spin.
def beat (s t : ℝ) := s*t*π/6

theorem alias_half (n : ℕ) :
    cos (12 * beat 7 (n/2)) = cos (12 * beat 1 (n/2)) := by
  rw [show 12 * beat 7 (n/2) = 12 * beat 1 (n/2) + (↑(3*n) : ℝ) * (2*π) by
    unfold beat; push_cast; ring, cos_add_nat_mul_two_pi]

theorem opposite_third (n : ℕ) :
    sin (3*beat 7 n) = -sin (3*beat 1 n) := by
  rw [show 3 * beat 7 n = -(3 * beat 1 n) + (↑(2*n) : ℝ) * (2*π) by
    unfold beat; push_cast; ring, sin_add_nat_mul_two_pi, sin_neg]

theorem odd_third (k : ℕ) :
    cos (3*beat 1 (2*k+1)) = 0 ∧ cos (3*beat 7 (2*k+1)) = 0 ∧
    sin (3*beat 1 (2*k+1))^2 = 1 := by
  have h : cos (3*beat 1 (2*k+1)) = 0 := by
    rw [show 3*beat 1 (2*k+1) = k * π + π/2 by unfold beat; ring,
      cos_add, cos_pi_div_two, sin_nat_mul_pi]
    ring
  have g : cos (3*beat 7 (2*k+1)) = 0 := by
    rw [show 3*beat 7 (2*k+1) = -(3*beat 1 (2*k+1)) + (↑(4*k+2) : ℝ) * (2*π) by
      unfold beat; push_cast; ring, cos_add_nat_mul_two_pi, cos_neg, h]
  exact ⟨h,g,by simpa [h] using sin_sq_add_cos_sq (3*beat 1 (2*k+1))⟩

def bracket (e x : ℝ) := 1 + e * cos (12*x)

theorem full_period (e x : ℝ) (n : ℕ) :
    bracket e (x + beat 1 n) = bracket e x := by
  unfold bracket
  rw [show 12*(x+beat 1 n) = 12*x+n*(2*π) by unfold beat;ring,
    cos_add_nat_mul_two_pi]

theorem exponent_gap : (11:ℝ)/3 < 12/π := by
  rw [lt_div_iff₀ pi_pos]
  linarith [pi_lt_d2]

def logRate (a e x u : ℝ) := a + (12/π) * u + log (bracket e x)

theorem endpoint_slope (a e x u v : ℝ) (n : ℕ) (hne : v ≠ u) :
    (logRate a e (x+beat 1 n) v - logRate a e x u)/(v-u) = 12/π ∧
    (logRate a e (x+beat 1 n) v - logRate a e x u)/(v-u) ≠ 11/3 := by
  have h : (logRate a e (x+beat 1 n) v - logRate a e x u)/(v-u) = 12/π := by
    unfold logRate
    rw [full_period, div_eq_iff (sub_ne_zero.mpr hne)]
    ring
  exact ⟨h,h.symm ▸ exponent_gap.ne'⟩

theorem clock_cost (p q a b u v : ℝ) (h : v ≠ u) :
    ((p*v-b)-(p*u-a))/(v-u) = q ↔ b-a=(p-q)*(v-u) := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  constructor <;> intro z <;> linarith

theorem no_two_cycle_readout {X : Type} (step : X → X) (x : X) (closed : step (step x) = x)
    (read : X → ℕ) (w : read (step (step x)) = (read x + 2) % 12) : False := by
  rw [closed] at w
  omega

end Beat
