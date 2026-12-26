module

public import TriOctagon.FocusBand
public import TriOctagon.Crystal

/-!
Scaling both waist dimensions at once. Certificates for the default focus
geometry use exact rational decimals and R = √3/6.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.FocusScaling
open FocusBand

variable (g : Geometry)

def resize (k : ℝ) : Geometry := {g with r := k*g.r, b := k*g.b}

theorem waist_scaled (k : ℝ) : waist (resize g k) = k^2 * waist g := by
  simp only [waist,resize]
  ring

theorem radial_cost (k : ℝ) (p : 0 < k) (h : valid g) :
    liftX (resize g k) = liftX g / k^4 := by
  have b := waist_pos g h
  rw [liftX,waist_scaled,liftX]
  simp only [resize]
  field_simp

theorem axial_cost (k : ℝ) (p : 0 < k) (h : valid g) :
    costZ (resize g k) = costZ g / k^4 := by
  have b := waist_pos g h
  rw [costZ,waist_scaled,costZ]
  field_simp

theorem preserved (k : ℝ) (p : 0 < k) (h : valid g) (s : ℝ) :
    radial (resize g k) (k^4*s) = radial g s ∧ axial (resize g k) (k^4*s) = axial g s := by
  rw [radial,axial,radial,axial,radial_cost g k p h,axial_cost g k p h]
  change outerX g + k^4*s*(liftX g/k^4) = _ ∧ outerZ g - k^4*s*(costZ g/k^4) = _
  constructor <;> field_simp

theorem thresholds (k : ℝ) (p : 0 < k) (h : valid g) :
    lo (resize g k) = k^4*lo g ∧ hi (resize g k) = k^4*hi g ∧
    equal (resize g k) = k^4*equal g := by
  rw [lo,hi,equal,radial_cost g k p h,axial_cost g k p h,← add_div]
  change -outerX g / (liftX g/k^4) = _ ∧ outerZ g / (costZ g/k^4) = _ ∧
    (outerZ g - outerX g) / ((liftX g + costZ g)/k^4) = _
  simp only [lo,hi,equal,div_div_eq_mul_div]
  constructor
  · ring
  constructor <;> ring

theorem halve (h : valid g) (s : ℝ) : margin (resize g (1/2)) (s/16) = margin g s := by
  obtain ⟨a,b⟩ := preserved g (1/2) (by norm_num) h s
  rw [margin,show s/16 = (1/2:ℝ)^4*s by ring,a,b]
  rfl

def exampleG : Geometry := ⟨Real.sqrt 3/6,0.032,0.5,0.115,0.027⟩

theorem example_limits :
    0.00195088 < lo exampleG ∧ lo exampleG < 0.00195089 ∧
    0.00693483 < hi exampleG ∧ hi exampleG < 0.00693484 ∧
    0.00458022 < equal exampleG ∧ equal exampleG < 0.00458023 := by
  norm_num [lo,hi,equal,outerX,outerZ,liftX,costZ,top,waist,exampleG,div_pow,Crystal.sqrt_three_sq]

theorem example_focus :
    0.00195 < lo exampleG ∧ 18.84 < margin exampleG 0.004 ∧ hi exampleG < 0.00694 := by
  rw [margin,lt_min_iff]
  norm_num [lo,hi,radial,axial,outerX,outerZ,liftX,costZ,top,waist,exampleG,div_pow,
    Crystal.sqrt_three_sq]

end TriOctagon.FocusScaling
