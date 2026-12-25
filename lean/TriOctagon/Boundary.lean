module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Spherical extensions and strict inner-arc thresholds

These are independent static models. Their scalar parameters use different
units, and neither parameter denotes elapsed time.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Boundary

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

def dot (p q : Point) := p.x * q.x + p.y * q.y + p.z * q.z
def along (p d : Point) (t : ℝ) : Point :=
  ⟨p.x + t*d.x, p.y + t*d.y, p.z + t*d.z⟩

def distance (p q : Point) :=
  Real.sqrt ((p.x - q.x)^2 + (p.y - q.y)^2 + (p.z - q.z)^2)

/-- Point p is the edge midpoint and d is its unit direction. -/
structure Frame (w : ℝ) (p d : Point) : Prop where
  midpoint : dot p p = w^2 / 3
  unit : dot d d = 1
  tangent : dot p d = 0

def radiusSq (w t : ℝ) := w^2 / 3 + t^2
def halfEdge (w : ℝ) := (Real.sqrt 2 - 1) * w / 2

variable {w : ℝ} {p d : Point}

theorem radial_section (f : Frame w p d) (t : ℝ) :
    dot (along p d t) (along p d t) = radiusSq w t := by
  calc
    _ = dot p p + 2*t*dot p d + t^2 * dot d d := by
      simp only [along, dot]
      ring
    _ = _ := by rw [f.midpoint, f.unit, f.tangent]; unfold radiusSq; ring

theorem line_distance (hd : dot d d = 1) (p : Point) (s t : ℝ) :
    distance (along p d s) (along p d t) = |s - t| := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold distance
  congr 1
  conv => rhs; rw [← mul_one ((s-t)^2), ← hd]
  simp only [along, dot]
  ring

theorem lengths (f : Frame w p d) {t : ℝ} (ht : 0 ≤ t) (he : halfEdge w ≤ t) :
    distance (along p d t) (along p d (-t)) = 2*t ∧
    distance (along p d t) (along p d (halfEdge w)) = t - halfEdge w ∧
    distance (along p d (-t)) (along p d (-halfEdge w)) = t - halfEdge w := by
  rw [line_distance f.unit, line_distance f.unit, line_distance f.unit,
      abs_of_nonneg (show 0 ≤ t - -t by linarith), abs_of_nonneg (sub_nonneg.mpr he),
      abs_of_nonpos (show -t - -halfEdge w ≤ 0 by linarith)]
  constructor
  · ring
  · exact ⟨rfl, by ring⟩

def eventA (w : ℝ) := w/2
def eventB (w : ℝ) := (1 + Real.sqrt 2)*w/2

private theorem sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem event_order (hw : 0 < w) :
    0 < halfEdge w ∧ halfEdge w < eventA w ∧ eventA w < eventB w := by
  have lo : 1 < Real.sqrt 2 := by nlinarith [sq2, Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < 2 := by nlinarith [sq2]
  unfold eventA eventB halfEdge
  have := mul_lt_mul_of_pos_right lo hw
  have := mul_lt_mul_of_pos_right hi hw
  constructor
  · linarith
  constructor <;> linarith

theorem event_A_lengths (w : ℝ) :
    2 * eventA w = w ∧ eventA w - halfEdge w = (1 - Real.sqrt 2/2)*w ∧
    radiusSq w (eventA w) = 7*w^2/12 := by
  unfold radiusSq eventA halfEdge
  exact ⟨by ring, by ring, by ring⟩

theorem event_B_lengths (w : ℝ) :
    2 * eventB w = (1 + Real.sqrt 2) * w ∧ eventB w - halfEdge w = w ∧
    radiusSq w (eventB w) = (13/12 + Real.sqrt 2/2)*w^2 := by
  unfold radiusSq eventB halfEdge
  refine ⟨by ring, by ring, ?_⟩
  linear_combination (w^2/4) * sq2

end TriOctagon.Boundary

namespace TriOctagon.Gate

/-- Reduced angular sector in the concentric spinning-contact model. -/
def Sector (t : ℝ) := 0 ≤ t ∧ t ≤ 1/2
def f₁ (t : ℝ) := 1 + Real.sqrt (2*(t^2 + (1-t)^2))
def f₂ (t : ℝ) := 1-t + Real.sqrt (2*(1+t^2))
def f₃ (t : ℝ) := t + Real.sqrt (2*(1+(1-t)^2))

/-- A tangent support is excluded by strict comparison. -/
def Opens (s t : ℝ) := 2 < s*f₁ t ∨ 2 < s*f₂ t ∨ 2 < s*f₃ t
def Triple (s t : ℝ) := 2 < s*f₁ t ∧ 2 < s*f₂ t ∧ 2 < s*f₃ t

def firstScale := 2*(Real.sqrt 2 - 1)
def fullScale := 4/(1 + Real.sqrt 10)
def tripleScale := 2*(3 + Real.sqrt 2)/9
def triplePoint := (11 - 6*Real.sqrt 2)/7

private theorem sq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem sq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)

private theorem upper₂ {t : ℝ} (ht : 0 ≤ t) (hi : t ≤ 1) :
    f₂ t ≤ 1 + Real.sqrt 2 := by
  have : Real.sqrt (2*(1+t^2)) ≤ Real.sqrt 2 + t := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) ht, ?_⟩
    have h : 1 < Real.sqrt 2 := by nlinarith [sq2, Real.sqrt_nonneg 2]
    nlinarith [sq2, mul_nonneg ht (sub_nonneg.mpr hi)]
  unfold f₂
  linarith

theorem max_bound {t : ℝ} (h : Sector t) :
    f₁ t ≤ 1 + Real.sqrt 2 ∧ f₂ t ≤ 1 + Real.sqrt 2 ∧ f₃ t ≤ 1 + Real.sqrt 2 := by
  obtain ⟨ht, hi⟩ := h
  have hu : t ≤ 1 := by linarith
  refine ⟨?_, upper₂ ht hu, ?_⟩
  · apply add_le_add_right
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
  · have := upper₂ (sub_nonneg.mpr hu) (show 1-t ≤ 1 by linarith)
    rwa [f₂, sub_sub_cancel] at this

private theorem compare {s threshold v : ℝ} (hv : 0 < v) (he : threshold*v = 2) :
    2 < s*v ↔ threshold < s := by
  rw [← he, mul_lt_mul_iff_left₀ hv]

theorem first_crossing {s : ℝ} (hs : 0 ≤ s) :
    (∃ t, Sector t ∧ Opens s t) ↔ firstScale < s := by
  have hc : 2 < s*(1 + Real.sqrt 2) ↔ firstScale < s := by
    apply compare (by linarith [Real.sqrt_nonneg 2])
    unfold firstScale
    linear_combination 2 * sq2
  rw [← hc]
  constructor
  · rintro ⟨t, ht, ha | hb | hc'⟩
    · exact ha.trans_le (mul_le_mul_of_nonneg_left (max_bound ht).1 hs)
    · exact hb.trans_le (mul_le_mul_of_nonneg_left (max_bound ht).2.1 hs)
    · exact hc'.trans_le (mul_le_mul_of_nonneg_left (max_bound ht).2.2 hs)
  · intro hh
    refine ⟨0, by norm_num [Sector], Or.inl ?_⟩
    simpa [f₁] using hh

theorem lower₂ {t : ℝ} (h : Sector t) : (1 + Real.sqrt 10)/2 ≤ f₂ t := by
  obtain ⟨ht, hi⟩ := h
  have hp : 3 < Real.sqrt 10 := by nlinarith [sq10, Real.sqrt_nonneg 10]
  have : t + (Real.sqrt 10-1)/2 ≤ Real.sqrt (2*(1+t^2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq10, mul_nonneg (sub_nonneg.mpr hi)
      (show 0 ≤ Real.sqrt 10 - 3/2 - t by linarith)]
  unfold f₂
  linarith

theorem full_crossing {s : ℝ} (hs : 0 ≤ s) :
    (∀ t, Sector t → Opens s t) ↔ fullScale < s := by
  have hp : 3 < Real.sqrt 10 := by nlinarith [sq10, Real.sqrt_nonneg 10]
  have hc : 2 < s*((1 + Real.sqrt 10)/2) ↔ fullScale < s := by
    apply compare (by linarith)
    unfold fullScale
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by linarith : 1 + Real.sqrt 10 ≠ 0)]
    norm_num
  rw [← hc]
  constructor
  · intro ho
    have ha : f₁ (1/2) ≤ (1 + Real.sqrt 10)/2 := by
      norm_num [f₁]
      linarith
    have hb : f₂ (1/2) ≤ (1 + Real.sqrt 10)/2 := by
      unfold f₂
      rw [← le_sub_iff_add_le']
      apply Real.sqrt_le_iff.mpr
      exact ⟨by linarith, by nlinarith [sq10]⟩
    have hc' : f₃ (1/2) ≤ (1 + Real.sqrt 10)/2 := by
      simpa only [f₂, f₃, show (1:ℝ)-1/2 = 1/2 by norm_num] using hb
    rcases ho (1/2) (by norm_num [Sector]) with a | b | c
    · exact a.trans_le (mul_le_mul_of_nonneg_left ha hs)
    · exact b.trans_le (mul_le_mul_of_nonneg_left hb hs)
    · exact c.trans_le (mul_le_mul_of_nonneg_left hc' hs)
  · exact fun hh _ ht => Or.inr (Or.inl (hh.trans_le (mul_le_mul_of_nonneg_left (lower₂ ht) hs)))

def tripleSupport := 9*(3 - Real.sqrt 2)/7

theorem triple_bounds :
    0 < triplePoint ∧ triplePoint < 1/2 ∧ 2 < tripleSupport := by
  have lo : 4/3 < Real.sqrt 2 := by nlinarith [sq2, Real.sqrt_nonneg 2]
  have hi : Real.sqrt 2 < 13/9 := by nlinarith [sq2]
  unfold triplePoint tripleSupport
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem tie₁ :
    2*(triplePoint^2 + (1-triplePoint)^2) = (tripleSupport-1)^2 := by
  unfold tripleSupport triplePoint
  linear_combination (9/7) * sq2

private theorem tie₃ :
    2*(1+(1-triplePoint)^2) = (tripleSupport-triplePoint)^2 := by
  unfold tripleSupport triplePoint
  linear_combination (9/7) * sq2

theorem triple_values :
    f₁ triplePoint = tripleSupport ∧ tripleSupport < f₂ triplePoint ∧
    f₃ triplePoint = tripleSupport := by
  obtain ⟨lo, hi, hk⟩ := triple_bounds
  unfold f₁ f₂ f₃
  rw [tie₁, tie₃, Real.sqrt_sq (by linarith : 0 ≤ tripleSupport - 1),
    Real.sqrt_sq (by linarith : 0 ≤ tripleSupport - triplePoint)]
  refine ⟨by ring, ?_, by ring⟩
  rw [← sub_lt_iff_lt_add']
  apply (Real.lt_sqrt (by linarith)).mpr
  nlinarith [tie₃, mul_pos (show 0 < 1 - 2*triplePoint by linarith)
    (show 0 < 2*tripleSupport - 3 by linarith)]

theorem triple_limit {t : ℝ} (h : Sector t) :
    f₁ t ≤ tripleSupport ∨ f₃ t ≤ tripleSupport := by
  obtain ⟨lo, hi, hk⟩ := triple_bounds
  obtain ⟨ht, hu⟩ := h
  rcases le_total triplePoint t with he | he
  · left
    rw [← triple_values.1]
    apply add_le_add_right
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 1-t-triplePoint by linarith)]
  · right
    unfold f₃
    rw [← le_sub_iff_add_le']
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [tie₃, mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ triplePoint + t + 2 * tripleSupport - 4 by linarith)]

theorem triple_product : tripleScale * tripleSupport = 2 := by
  unfold tripleSupport tripleScale
  linear_combination (-2/7) * sq2

theorem triple_tangency :
    tripleScale * f₁ triplePoint = 2 ∧ 2 < tripleScale * f₂ triplePoint ∧
    tripleScale * f₃ triplePoint = 2 := by
  have hs : 0 < tripleScale := by unfold tripleScale; linarith [Real.sqrt_nonneg 2]
  rw [triple_values.1, triple_values.2.2, triple_product]
  exact ⟨rfl, triple_product.symm.trans_lt (mul_lt_mul_of_pos_left triple_values.2.1 hs), rfl⟩

theorem triple_crossing {s : ℝ} (hs : 0 ≤ s) :
    (∃ t, Sector t ∧ Triple s t) ↔ tripleScale < s := by
  have hc : 2 < s*tripleSupport ↔ tripleScale < s :=
    compare (by linarith [triple_bounds.2.2]) triple_product
  rw [← hc]
  constructor
  · rintro ⟨t, ht, a, _, c⟩
    rcases triple_limit ht with ha | hc'
    · exact a.trans_le (mul_le_mul_of_nonneg_left ha hs)
    · exact c.trans_le (mul_le_mul_of_nonneg_left hc' hs)
  · intro hh
    obtain ⟨lo, hi, _⟩ := triple_bounds
    refine ⟨triplePoint, ⟨lo.le, hi.le⟩, ?_⟩
    unfold Triple
    rw [triple_values.1, triple_values.2.2]
    exact ⟨hh, hh.trans_le (mul_le_mul_of_nonneg_left triple_values.2.1.le hs), hh⟩

end TriOctagon.Gate
