module

public import TriOctagon.OpposedDrive
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
Central curvature test of the isolated three-ring field used in focus-field.js.
The formulas for force and curvatures are inputs. All tests are exact, with
no display tolerances. Positive curvature is local and says nothing about
remote minima or the time needed to approach the origin.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.FocusBand

structure Geometry where
  R : ℝ
  a : ℝ
  H : ℝ
  r : ℝ
  b : ℝ

variable (g : Geometry)

def top := g.R^2 + g.a^2 + g.H^2
def waist := g.r^2 + g.b^2
def outerX := 4 * (g.R^2 - g.H^2 - g.a^2) / (top g)^3
def outerZ := 4 * (3*g.H^2 - g.R^2 - g.a^2) / (top g)^3
def liftX := 2 * (g.r^2 - g.b^2) / (waist g)^3
def costZ := 2 / (waist g)^2
def force (tilt : ℝ) := -4 * tilt * g.H / (top g)^2
def radial (s : ℝ) := outerX g + s * liftX g
def axial (s : ℝ) := outerZ g - s * costZ g
def lo := -outerX g / liftX g
def hi := outerZ g / costZ g
def equal := (outerZ g - outerX g) / (liftX g + costZ g)
def margin (s : ℝ) := min (radial g s) (axial g s)
def valid := 0 < g.H ∧ g.b^2 < g.r^2

theorem top_pos (h : valid g) : 0 < top g := by
  have p := h.1
  unfold top
  positivity

theorem waist_pos (h : valid g) : 0 < waist g := by
  unfold waist
  linarith [h.2,sq_nonneg g.b]

theorem indices (h : valid g) : 0 < liftX g ∧ 0 < costZ g := by
  have p := waist_pos g h
  have q := sub_pos.mpr h.2
  unfold liftX costZ
  constructor <;> positivity

theorem force_imbalance (tilt : ℝ) :
    force g tilt = -2 * OpposedDrive.imbalance tilt * g.H / (top g)^2 := by
  rw [force, OpposedDrive.difference]
  ring

theorem centered (h : valid g) (tilt : ℝ) : force g tilt = 0 ↔ tilt = 0 := by
  simp [force,div_eq_zero_iff,ne_of_gt h.1,ne_of_gt (top_pos g h)]

theorem band (h : valid g) (s : ℝ) :
    0 < margin g s ↔ lo g < s ∧ s < hi g := by
  obtain ⟨a,b⟩ := indices g h
  rw [margin, lt_min_iff, radial, axial, lo, hi, div_lt_iff₀ a, lt_div_iff₀ b]
  constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith

theorem equal_curvature (h : valid g) : radial g (equal g) = axial g (equal g) := by
  obtain ⟨a,b⟩ := indices g h
  rw [radial,axial,equal]
  field_simp
  ring

theorem unique_best (h : valid g) (s : ℝ) (hs : s ≠ equal g) :
    margin g s < margin g (equal g) := by
  obtain ⟨a,b⟩ := indices g h
  rw [margin,margin,equal_curvature g h,min_self,min_lt_iff]
  rcases lt_or_gt_of_ne hs with e | e
  · left
    rw [← equal_curvature g h,radial,radial]
    exact add_lt_add_right (mul_lt_mul_of_pos_right e a) _
  · right
    rw [axial,axial]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right e b) _

/-- The quantity deciding whether the two strict inequalities overlap.
    A positive physical strength additionally requires positive outerZ. -/
def discriminant :=
  (g.H^2 - g.a^2)*g.r^2 - (2*g.H^2 - g.R^2)*g.b^2

theorem numerator (h : valid g) :
    outerX g * costZ g + outerZ g * liftX g =
    16 * discriminant g / ((top g)^3 * (waist g)^3) := by
  have a := top_pos g h
  have b := waist_pos g h
  unfold outerX outerZ liftX costZ
  field_simp
  unfold waist discriminant
  ring

theorem band_nonempty (h : valid g) : lo g < hi g ↔ 0 < discriminant g := by
  obtain ⟨a,b⟩ := indices g h
  have t := top_pos g h
  have w := waist_pos g h
  have e : lo g < hi g ↔ 0 < outerX g*costZ g + outerZ g*liftX g := by
    rw [lo,hi,div_lt_div_iff₀ a b]
    constructor <;> intro <;> linarith
  rw [e,numerator g h,lt_div_iff₀ (by positivity),zero_mul]
  constructor <;> intro <;> linarith

theorem positive_strength (h : valid g) :
    (∃ s, 0 < s ∧ 0 < margin g s) ↔
      g.R^2 + g.a^2 < 3*g.H^2 ∧ 0 < discriminant g := by
  have a := top_pos g h
  have high : 0 < hi g ↔ g.R^2 + g.a^2 < 3*g.H^2 := by
    rw [hi,lt_div_iff₀ (indices g h).2,zero_mul,outerZ,lt_div_iff₀ (by positivity),zero_mul]
    constructor <;> intro <;> linarith
  rw [← high,← band_nonempty g h]
  simp only [band g h]
  constructor
  · rintro ⟨s,z,u,v⟩
    exact ⟨z.trans v,u.trans v⟩
  · rintro ⟨u,v⟩
    obtain ⟨s,w,j⟩ := exists_between (max_lt u v)
    exact ⟨s,(max_lt_iff.mp w).1,(max_lt_iff.mp w).2,j⟩

theorem optimum_positive (h : valid g) :
    0 < equal g ↔ g.R^2 < 2*g.H^2 := by
  have a := top_pos g h
  obtain ⟨b,c⟩ := indices g h
  rw [equal,lt_div_iff₀ (add_pos b c),zero_mul,outerZ,outerX,← sub_div,
    lt_div_iff₀ (by positivity),zero_mul]
  constructor <;> intro <;> linarith

end TriOctagon.FocusBand
