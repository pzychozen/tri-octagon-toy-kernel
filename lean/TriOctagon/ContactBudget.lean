module

public import TriOctagon.OpposedDrive
public import TriOctagon.ReturnGates

/-!
NGI Mirror: conditional decoding and the local signed selector.
A fair independent sign and no information on a miss are assumptions.
Nothing here asserts the frequencies observed in the simulations.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ContactBudget

def accuracy (p q : ℝ) := (1-p)/2 + p*q

theorem excess (p q : ℝ) : accuracy p q - 1/2 = p*(q-1/2) := by
  unfold accuracy
  ring

theorem disconnected (q : ℝ) : accuracy 0 q = 1/2 := by simp [accuracy]

theorem ceiling (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1) :
    accuracy p q ≤ (1+p)/2 := by
  unfold accuracy
  linarith [mul_le_mul_of_nonneg_left hq hp]

theorem overlap_needed (p q a : ℝ) (hp : 0 ≤ p) (hq : q ≤ 1)
    (goal : a ≤ accuracy p q) : 2*a-1 ≤ p := by
  linarith [ceiling p q hp hq]

theorem better (p q u v : ℝ) :
    accuracy p q < accuracy u v ↔ p*(q-1/2) < u*(v-1/2) := by
  rw [←excess,←excess]
  exact (sub_lt_sub_iff_right _).symm

theorem pilot_bound {q : ℝ} (hq : q ≤ 1) :
    accuracy (47896/230400) q < 604/1000 := by
  linarith [ceiling (47896/230400) q (by norm_num) hq]

-- Exact arithmetic checks on supplied counts, separate from the probability bound.
theorem pilot_errors :
    (47166 + 91286 : ℕ) = 138452 ∧
    (182504 - 91286 : ℕ) = 91218 ∧
    (91218 : ℚ) / 91948 > 99/100 := by norm_num

theorem capped_contrast :
    (128338 - 128328 : ℚ)/230400 < 1/20000 ∧
    (129782 - 128328 : ℚ)/230400 > 6/1000 := by norm_num

-- Nonnegative local clearances of the two proposed contacts.
def tilt (u d : ℝ) := ((u-d)/8)/(u+d)
def axial (u d h a : ℝ) := -4*h*tilt u d / a^2

theorem reverse (u d h a : ℝ) : axial d u h a = - axial u d h a := by
  unfold axial tilt
  rw [add_comm d u, ← neg_sub u d]
  ring

theorem identical_product (u d : ℝ) :
    OpposedDrive.overlap (tilt u d) = OpposedDrive.overlap (tilt d u) := by
  have h : tilt d u = -tilt u d := by
    unfold tilt
    rw [add_comm d u, ←neg_sub u d]
    ring
  rw [h]
  unfold OpposedDrive.overlap OpposedDrive.plus OpposedDrive.minus
  ring

theorem select_upper (u d h a : ℝ) (live : 0 < u+d) (height : 0 < h) (unit : 0 < a) :
    axial u d h a < 0 ↔ d < u := by
  have e : axial u d h a = -(4*h/(8*(u+d)*a^2)) * (u-d) := by
    unfold axial tilt
    field_simp
  have pos : 0 < 4*h/(8*(u+d)*a^2) := by positivity
  rw [e, neg_mul,neg_lt_zero, mul_pos_iff_of_pos_left pos,sub_pos]

theorem equal_ends (u h a : ℝ) : axial u u h a = 0 := by
  simp [axial,tilt]

end TriOctagon.ContactBudget
