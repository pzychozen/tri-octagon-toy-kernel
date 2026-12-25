module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Signed hex-crystal slices and the cube handoff

Centred, physical panel widths. No evolution law is attached to the offset.
The two real coordinates of each section factor are measured relative to
its own upper radial direction. See CRYSTAL.md for the source dictionary.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Crystal

abbrev XY := ℝ × ℝ

def sqRadius (p : XY) : ℝ := p.1 ^ 2 + p.2 ^ 2

def mirror (p : XY) : XY := (p.1, -p.2)

def twist (q : ℝ) (p : XY) : XY := (p.1 + q * p.2, p.2 - q * p.1)

theorem twist_gain (q : ℝ) (p : XY) :
    sqRadius (twist q p) = (1 + q ^ 2) * sqRadius p := by
  simp only [sqRadius, twist]
  ring

theorem reflect_twist (q : ℝ) (p : XY) :
    mirror (twist q p) = twist (-q) (mirror p) := by
  apply Prod.ext <;> simp only [mirror, twist] <;> ring

theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

def hand (plus : Bool) : ℝ := if plus then 1 else -1

/-- At depth l, interpolate to the lower vertex at signed step m.
The argument c is 1/2 for m=1, and -1/2 for m=2. Both sines are √3/2. -/
def sliceFactor (plus : Bool) (c l q : ℝ) : XY :=
  (1 - l + l * (c + Real.sqrt 3 * q / 2),
    hand plus * l * (Real.sqrt 3 / 2 - c * q))

def orbitS (plus : Bool) (l q : ℝ) := sliceFactor plus (1/2) l q
def orbitD (plus : Bool) (l q : ℝ) := sliceFactor plus (-1/2) l q
def reference (plus : Bool) (l q : ℝ) : XY := (1, -hand plus * l * q)

theorem squared_gap (plus : Bool) (a l q : ℝ) :
    a^2 * sqRadius (orbitS plus l q) - a^2 * sqRadius (orbitD plus l q) =
      2 * a^2 * l * (1-l) := by
  cases plus <;> simp [sqRadius, orbitS, orbitD, sliceFactor, hand] <;> ring

/-- This form does not divide by h or by the ring radius. -/
theorem gap_height (plus : Bool) (h a l q : ℝ) :
    2 * h^2 * (a^2 * sqRadius (orbitS plus l q) - a^2 * sqRadius (orbitD plus l q)) =
      a^2 * (h^2 - (h * (1 - 2*l))^2) := by
  rw [squared_gap]
  ring

/-- Exactly which depths are indistinguishable to the gap measurement? -/
theorem gap_ambiguity (p p' : Bool) (l l' q q' : ℝ) :
    sqRadius (orbitS p l q) - sqRadius (orbitD p l q) =
       sqRadius (orbitS p' l' q') - sqRadius (orbitD p' l' q') ↔
    l = l' ∨ l + l' = 1 := by
  have eq (b : Bool) (d u : ℝ) :
      sqRadius (orbitS b d u) - sqRadius (orbitD b d u) = 2 * d * (1-d) := by
    simpa using squared_gap b 1 d u
  rw [eq, eq]
  constructor
  · intro he
    have hz : (l - l') * (l + l' - 1) = 0 := by
      linear_combination (-1/2) * he
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · rintro (rfl | h)
    · rfl
    · rw [show l' = 1 - l by linarith]
      ring

theorem scaffold_difference (plus : Bool) (l q : ℝ) :
    sqRadius (orbitS plus l q) - sqRadius (reference plus l q) =
      l * (1-l) * (Real.sqrt 3 * q - 1) := by
  cases plus <;> simp [sqRadius, orbitS, sliceFactor, reference, hand] <;>
    linear_combination (l^2 * (1+q^2) / 4) * sqrt_three_sq

/-- At a boundary depth the two radii agree for every q. -/
theorem equal_radius_iff (plus : Bool) (l q : ℝ) :
    sqRadius (orbitS plus l q) = sqRadius (reference plus l q) ↔
      l = 0 ∨ l = 1 ∨ Real.sqrt 3 * q = 1 := by
  rw [← sub_eq_zero, scaffold_difference, mul_eq_zero, mul_eq_zero, sub_eq_zero,
      sub_eq_zero, or_assoc, show (1 : ℝ) = l ↔ l = 1 from eq_comm]

def apothem (w : ℝ) : ℝ := w * Real.sqrt 3 / 6

theorem equal_radius_interior (plus : Bool) {l w : ℝ}
    (lo : 0 < l) (hi : l < 1) (hw : 0 < w) (t : ℝ) :
    sqRadius (orbitS plus l (|t| / apothem w)) =
      sqRadius (reference plus l (|t| / apothem w)) ↔ |t| = w/6 := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < apothem w := div_pos (mul_pos hw hp) (by norm_num)
  rw [equal_radius_iff, or_iff_right lo.ne', or_iff_right hi.ne,
      ← mul_div_assoc, div_eq_iff hr.ne', one_mul]
  rw [show apothem w = Real.sqrt 3 * (w/6) by unfold apothem; ring]
  exact mul_right_inj' hp.ne'

theorem handoff_in_domain {w : ℝ} (hw : 0 < w) :
    w/6 < (Real.sqrt 2 - 1) * w/2 := by
  have hs : (4:ℝ)/3 < Real.sqrt 2 := by
    nlinarith [sqrt_two_sq, Real.sqrt_nonneg 2]
  nlinarith [mul_lt_mul_of_pos_right hs hw]

theorem handoff_ratio {w : ℝ} (hw : 0 < w) :
    (w / 6) / apothem w = Real.sqrt 3 / 3 := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr : 0 < apothem w := div_pos (mul_pos hw hp) (by norm_num)
  rw [div_eq_iff hr.ne']
  unfold apothem
  linear_combination (-w/18) * sqrt_three_sq

theorem handoff_conjugacy (plus : Bool) (l : ℝ) :
    orbitS plus l (Real.sqrt 3 / 3) = mirror (reference plus l (Real.sqrt 3 / 3)) := by
  apply Prod.ext
  · simp only [orbitS, sliceFactor, mirror, reference]
    linear_combination (l / 6) * sqrt_three_sq
  · simp only [orbitS, sliceFactor, mirror, reference]
    ring

theorem handoff_gain :
    1 + (Real.sqrt 3 / 3)^2 = (2 * Real.sqrt 3 / 3)^2 := by
  linear_combination (-1/3) * sqrt_three_sq

/-! ## Panel registration at the positive 30° turn -/

inductive Panel | A | B | C

def normal : Panel → XY
  | .A => (-Real.sqrt 3 / 2, 1/2)
  | .B => (0, -1)
  | .C => (Real.sqrt 3 / 2, 1/2)

def tip (w t : ℝ) (p : Panel) : XY :=
  let n := normal p
  (apothem w * n.1 + t * n.2, apothem w * n.2 - t * n.1)

theorem tip_radius (w t : ℝ) (p : Panel) :
    sqRadius (tip w t p) = (apothem w)^2 + t^2 := by
  have unit : sqRadius (normal p) = 1 := by
    cases p <;> simp only [normal, sqRadius] <;> first
      | ring1
      | linear_combination (1/4) * sqrt_three_sq
  calc
    _ = ((apothem w)^2 + t^2) * sqRadius (normal p) := by
      simp only [sqRadius, tip]
      ring
    _ = _ := by rw [unit, mul_one]

/-- The lab's integer corner label v gives signs in low-bit first order. -/
def bitSign (v j : ℕ) : ℝ := if v / 2^j % 2 = 0 then 1 else -1

def rotate30 (x : XY) : XY :=
  (Real.sqrt 3 / 2 * x.1 - x.2 / 2, x.1 / 2 + Real.sqrt 3 / 2 * x.2)

/-- Contact radius from the width, base radius factor and maximum gain. -/
def contactRadius (w : ℝ) := w * Real.sqrt 6 / 8 * (2 * Real.sqrt 3 / 3)

theorem contact_radius (w : ℝ) : contactRadius w = w * Real.sqrt 2 / 4 := by
  unfold contactRadius
  rw [show (6:ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  linear_combination (w*Real.sqrt 2/12) * sqrt_three_sq

/-- After dividing by √3, use the horizontal and axial components of
each unit cube basis vector, respectively. -/
theorem column_weights (w : ℝ) :
    contactRadius w / Real.sqrt 3 * Real.sqrt (2/3) = w/6 ∧
    contactRadius w / Real.sqrt 3 * (1/Real.sqrt 3) = w * Real.sqrt 2/12 := by
  rw [contact_radius, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),
      div_mul_div_comm, div_mul_div_comm, ← sq, sqrt_three_sq]
  constructor
  · linear_combination (w/12) * sqrt_two_sq
  · ring

/-- The signed sum of the projected cube axes at fixed width.
The horizontal column length is w/6 at the 30° contact. -/
def corner (w : ℝ) (v : ℕ) : XY :=
  let x := bitSign v 0
  let y := bitSign v 1
  let z := bitSign v 2
  rotate30 (w/6 * (x * (normal .A).1 + y * (normal .B).1 + z * (normal .C).1),
            w/6 * (x * (normal .A).2 + y * (normal .B).2 + z * (normal .C).2))

def cornerHeight (w : ℝ) (v : ℕ) : ℝ :=
  w * Real.sqrt 2 / 12 * (bitSign v 0 + bitSign v 1 + bitSign v 2)

def contactLabel (plus : Bool) : Panel → ℕ :=
  match plus with
  | true => fun p => match p with | .A => 2 | .B => 4 | .C => 1
  | false => fun p => match p with | .A => 6 | .B => 5 | .C => 3

theorem projected_registration (plus : Bool) (p : Panel) (w : ℝ) :
    corner w (contactLabel plus p) = tip w (hand plus * w/6) p := by
  cases plus <;> cases p <;> apply Prod.ext <;>
    norm_num [contactLabel, bitSign, corner, rotate30, normal, apothem, tip, hand] <;>
    ring_nf <;> rw [sqrt_three_sq] <;> ring

theorem contact_parity (plus : Bool) (p : Panel) :
    let v := contactLabel plus p
    bitSign v 0 * bitSign v 1 * bitSign v 2 = -hand plus := by
  cases plus <;> cases p <;> norm_num [contactLabel, bitSign, hand]

theorem contact_radius_sq (plus : Bool) (p : Panel) (w : ℝ) :
    sqRadius (corner w (contactLabel plus p)) = (w/3)^2 := by
  rw [projected_registration, tip_radius]
  cases plus <;> simp only [hand, apothem, Bool.false_eq_true, ↓reduceIte] <;>
    linear_combination (w^2/36) * sqrt_three_sq

theorem projected_registration_iff (plus : Bool) (p : Panel) (w t : ℝ) :
    corner w (contactLabel plus p) = tip w t p ↔ t = hand plus * w/6 := by
  rw [projected_registration]
  constructor
  · intro e
    have hx := congrArg Prod.fst e
    cases p <;> simp only [tip, normal] at hx <;> linarith
  · intro e
    rw [e]

def nextPanel : Panel → Panel
  | .A => .B
  | .B => .C
  | .C => .A

/-- Opposite labels are paired across consecutive panels. -/
theorem opposite_labels (p : Panel) :
    contactLabel true p + contactLabel false (nextPanel p) = 7 := by
  cases p <;> rfl

theorem opposite_signs (p : Panel) (j : Fin 3) :
    bitSign (contactLabel true p) j = -bitSign (contactLabel false (nextPanel p)) j := by
  obtain ⟨j,hj⟩ := j
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl <;> cases p <;> norm_num [contactLabel, nextPanel, bitSign]

theorem registration_height (plus : Bool) (p : Panel) (w : ℝ) :
    cornerHeight w (contactLabel plus p) = hand plus * w * Real.sqrt 2 / 12 := by
  cases plus <;> cases p <;>
    norm_num [contactLabel, bitSign, cornerHeight, hand] <;> ring

theorem height_separation (plus : Bool) (p : Panel) {w : ℝ} (hw : 0 < w) :
    -w / 2 < cornerHeight w (contactLabel plus p) := by
  rw [registration_height]
  have hn := Real.sqrt_nonneg 2
  have hl : Real.sqrt 2 < 6 := by nlinarith [sqrt_two_sq]
  cases plus <;> simp [hand] <;>
    nlinarith [mul_lt_mul_of_pos_right hl hw, mul_nonneg hw.le hn]

end TriOctagon.Crystal
