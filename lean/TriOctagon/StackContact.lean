module

public import TriOctagon.Boundary

/-!
# First approaching contact on one straight substep

The optional stack overlay calls `contact` in `notebook/TriOcta_Lab/web/return-draw.js`.
Here p is relative initial position, v is relative displacement over one substep
and d is the diameter of one seed. The polynomials use exact reals. The threshold
and final time clamp are considered separately. No claim about arithmetic rounding,
smooth flight guides between chord endpoints or processing simultaneous hits.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.StackContact
open Boundary

def diff (a b : Point) : Point := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Subtracting two linearly interpolated positions gives one relative chord. -/
theorem relative_chord (a₀ a₁ b₀ b₁ : Point) (t : ℝ) :
    diff (along a₀ (diff a₁ a₀) t) (along b₀ (diff b₁ b₀) t) =
      along (diff a₀ b₀) (diff (diff a₁ a₀) (diff b₁ b₀)) t := by
  simp only [diff, along, Point.mk.injEq]
  constructor
  · ring
  constructor <;> ring

/-- Signed excess of squared separation over squared diameter. -/
def gap (m q h t : ℝ) := m*t^2 + 2*q*t + h

def det (m q h : ℝ) := q^2 - m*h

/-- The branch for positive initial clearance avoids subtracting nearby roots. -/
def entry (m q h : ℝ) := if h ≤ 0 then 0 else h / (-q + Real.sqrt (det m q h))

theorem coefficients (p v : Point) (d t : ℝ) :
    dot (along p v t) (along p v t) - d^2 =
      gap (dot v v) (dot p v) (dot p p - d^2) t ∧
    dot (along p v t) v = dot p v + dot v v * t := by
  simp only [dot, along, gap]
  constructor <;> ring

theorem speed_nonneg (v : Point) : 0 ≤ dot v v := by
  unfold dot
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

theorem approaching_moves {p v : Point} (hq : dot p v < 0) : 0 < dot v v := by
  by_contra! h
  unfold dot at h hq
  have hx : v.x = 0 := by nlinarith [sq_nonneg v.y, sq_nonneg v.z]
  have hy : v.y = 0 := by nlinarith [sq_nonneg v.x, sq_nonneg v.z]
  have hz : v.z = 0 := by nlinarith [sq_nonneg v.x, sq_nonneg v.y]
  rw [hx, hy, hz] at hq
  linarith

variable {m q h t u : ℝ}

theorem completed_square (m q h t : ℝ) :
    m * gap m q h t = (q + m*t)^2 - det m q h := by
  unfold gap det
  ring

/-- Tangency gives zero radial velocity. Every strict approach at equality
forces positive discriminant, even at an endpoint. -/
theorem strict_det (hit : gap m q h t = 0) (approach : q + m*t < 0) :
    0 < det m q h := by
  have hs := completed_square m q h t
  rw [hit, mul_zero] at hs
  linarith [sq_pos_of_ne_zero approach.ne]

theorem tangent (hit : gap m q h t = 0) (hd : det m q h = 0) :
    q + m*t = 0 := by
  have hs := completed_square m q h t
  rw [hit, mul_zero, hd, sub_zero] at hs
  exact sq_eq_zero_iff.mp hs.symm

theorem separating (hm : 0 ≤ m) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    0 ≤ q + m*t := add_nonneg hq (mul_nonneg hm ht)

theorem overlap (hq : q < 0) (hh : h ≤ 0) :
    entry m q h = 0 ∧ gap m q h 0 ≤ 0 ∧ q + m*0 < 0 := by
  simp [entry, hh, gap, hq]

/-- For a strictly separated start, the rationalized root has negative radial dot. -/
theorem stable_root (hq : q < 0) (hh : 0 < h) (hd : 0 < det m q h) :
    0 < entry m q h ∧ q + m * entry m q h = -Real.sqrt (det m q h) := by
  have hp : 0 < -q + Real.sqrt (det m q h) :=
    add_pos (neg_pos.mpr hq) (Real.sqrt_pos.mpr hd)
  have hs := Real.sq_sqrt hd.le
  have he : entry m q h * (-q + Real.sqrt (det m q h)) = h := by
    rw [entry, ite_eq_right hh.not_ge, div_mul_cancel₀ _ hp.ne']
  refine ⟨by rw [entry, ite_eq_right hh.not_ge]; exact div_pos hh hp, ?_⟩
  apply mul_right_cancel₀ hp.ne'
  unfold det at hs he ⊢
  linear_combination m * he + hs

theorem root_hit (hm : 0 < m) (hq : q < 0) (hh : 0 < h) (hd : 0 < det m q h) :
    gap m q h (entry m q h) = 0 ∧ q + m * entry m q h < 0 := by
  have hr := (stable_root hq hh hd).2
  constructor
  · apply mul_left_cancel₀ hm.ne'
    rw [completed_square, hr, neg_sq, Real.sq_sqrt hd.le, sub_self, mul_zero]
  · rw [hr]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr hd)

/-- All earlier points are strictly outside. This statement refers to one chord. -/
theorem before (hm : 0 ≤ m) (hit : gap m q h u = 0) (approach : q + m*u < 0)
    (earlier : t < u) : 0 < gap m q h t := by
  have left : 0 < (t-u) * (2*(q+m*u)) := mul_pos_of_neg_of_neg
    (sub_neg.mpr earlier) (by linarith)
  have extra := mul_nonneg hm (sq_nonneg (t-u))
  unfold gap at hit ⊢
  linarith only [hit, left, extra]


/-- Unit-interval collision criterion. An already overlapping pair triggers only
at the initial instant. In every case the two spheres must be approaching. -/
def Hit (m q h t : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ q + m*t < 0 ∧
    ((t = 0 ∧ h ≤ 0) ∨ gap m q h t = 0)

theorem unique (hm : 0 ≤ m) (ht : Hit m q h t) (hu : Hit m q h u) : t = u := by
  have noEarlier : ∀ {x y : ℝ}, Hit m q h x → Hit m q h y → ¬ x < y := by
    rintro x y ⟨hx, _, _, hxc⟩ ⟨_, _, ha, hyc⟩ hxy
    rcases hyc with ⟨rfl, _⟩ | he
    · exact hx.not_gt hxy
    have hg := before hm he ha hxy
    rcases hxc with ⟨rfl, hh⟩ | hc
    · exact hh.not_gt (by simpa [gap] using hg)
    · exact hg.ne' hc
  exact le_antisymm (not_lt.mp (noEarlier hu ht)) (not_lt.mp (noEarlier ht hu))

/-- Exact threshold-free branch, including the endpoint t = 1. -/
theorem entry_iff (hm : 0 < m) :
    Hit m q h t ↔ q < 0 ∧ 0 < det m q h ∧ entry m q h ≤ 1 ∧ t = entry m q h := by
  have sound : ∀ u : ℝ, q < 0 → 0 < det m q h → u = entry m q h →
      0 ≤ u ∧ q + m*u < 0 ∧ ((u = 0 ∧ h ≤ 0) ∨ gap m q h u = 0) := by
    intro u hq hd hu
    subst u
    rcases le_or_gt h 0 with hh | hh
    · rw [(overlap (m := m) hq hh).1]
      exact ⟨le_rfl, (overlap hq hh).2.2, Or.inl ⟨rfl, hh⟩⟩
    · obtain ⟨he,ha⟩ := root_hit hm hq hh hd
      exact ⟨(stable_root hq hh hd).1.le, ha, Or.inr he⟩
  constructor
  · intro hit
    obtain ⟨ht, limit, ha, hc⟩ := hit
    have hq : q < 0 := by linarith [mul_nonneg hm.le ht]
    have hd : 0 < det m q h := by
      rcases hc with ⟨_,hh⟩ | he
      · exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hm.le hh)
          (sq_pos_of_ne_zero hq.ne))
      · exact strict_det he ha
    have hu : entry m q h ≤ t := by
      by_contra! hlt
      rcases le_or_gt h 0 with hh | hh
      · rw [(overlap hq hh).1] at hlt
        exact ht.not_gt hlt
      obtain ⟨he,hc'⟩ := root_hit hm hq hh hd
      have hpos := before hm.le he hc' hlt
      rcases hc with ⟨_,hn⟩ | he'
      · exact hh.not_ge hn
      · exact hpos.ne' he'
    obtain ⟨hlo, hap, hcond⟩ := sound _ hq hd rfl
    have hi := hu.trans limit
    exact ⟨hq,hd,hi,unique hm.le ⟨ht,limit,ha,hc⟩ ⟨hlo,hi,hap,hcond⟩⟩
  · rintro ⟨hq,hd,limit,rfl⟩
    obtain ⟨hlo,hap,hcond⟩ := sound _ hq hd rfl
    exact ⟨hlo,limit,hap,hcond⟩

/-- A bridge from the two scalar tests back to the actual three coordinates. -/
theorem geometric_entry (p v : Point) (d t : ℝ) (hm : 0 < dot v v) :
    let m := dot v v
    let q := dot p v
    let h := dot p p - d^2
    let n := along p v t
    (0 ≤ t ∧ t ≤ 1 ∧ dot n v < 0 ∧
      ((t = 0 ∧ dot p p ≤ d^2) ∨ dot n n = d^2)) ↔
      q < 0 ∧ 0 < det m q h ∧ entry m q h ≤ 1 ∧ t = entry m q h := by
  dsimp only
  rw [← entry_iff hm, Hit, (coefficients p v d t).2, ← (coefficients p v d t).1,
      sub_nonpos, sub_eq_zero]

/-- At tolerance δ the relative discriminant filter can only pass a positive
discriminant. A small but positive discriminant may still be filtered out. -/
theorem filtered {δ : ℝ} (hδ : 0 ≤ δ)
    (pass : δ * (q^2 + |m*h|) < det m q h) : 0 < det m q h :=
  lt_of_le_of_lt (mul_nonneg hδ (add_nonneg (sq_nonneg q) (abs_nonneg _))) pass

/-- If the unrounded root lies past 1, the clamped point remains outside and
approaching. Its squared clearance is bounded in terms of the time slack ε. -/
theorem clipped {ε : ℝ} (hm : 0 < m) (hq : q < 0) (hd : 0 < det m q h)
    (late : 1 < entry m q h) (pass : entry m q h ≤ 1 + ε) :
    0 < gap m q h 1 ∧ q + m*1 < 0 ∧ gap m q h 1 ≤ ε * (-2*q) := by
  have hh : 0 < h := by
    by_contra! hn
    rw [(overlap hq hn).1] at late
    linarith
  obtain ⟨he,ha⟩ := root_hit hm hq hh hd
  refine ⟨before hm.le he ha late, by linarith [mul_lt_mul_of_pos_left late hm], ?_⟩
  have a := mul_le_mul_of_nonneg_right (show entry m q h - 1 ≤ ε by linarith)
    (show 0 ≤ -2*q by linarith)
  have b := mul_le_mul_of_nonneg_left (show 1 ≤ (entry m q h)^2 by nlinarith) hm.le
  unfold gap at he ⊢
  linarith only [he, a, b]


/-- A genuine strict approach has a nonzero normal, even for the initial
overlap branch. The implementation also checks this directly. -/
theorem normal_nonzero {p v : Point} (ha : dot (along p v t) v < 0) :
    0 < dot (along p v t) (along p v t) := by
  apply approaching_moves (p := v)
  unfold dot at ha ⊢
  simpa only [mul_comm] using ha

/-- A grazing example with p = (-1,1,0), v = (2,0,0) and diameter 1. -/
theorem grazing_example :
    gap 4 (-2) 1 (1/2) = 0 ∧ ∀ t : ℝ, ¬ Hit 4 (-2) 1 t := by
  constructor
  · norm_num [gap]
  intro t h
  have hd := ((entry_iff (by norm_num : (0:ℝ) < 4)).mp h).2.1
  norm_num [det] at hd

/-- Widen the diameter of the grazing example by 10⁻¹⁵. In exact arithmetic
a strict crossing now exists, yet the relative threshold used in the Lab
(16 times the binary64 spacing at 1) suppresses it. -/
theorem grazing_filter :
    let d : ℝ := 1 + 1 / 10^15
    let h := 2 - d^2
    (∃ t, Hit 4 (-2) h t) ∧
      0 < det 4 (-2) h ∧ det 4 (-2) h ≤ 16 / 2^52 * ((-2)^2 + |4*h|) := by
  intro d h
  have hh : 0 < h := by norm_num [h,d]
  have hd : 0 < det 4 (-2) h := by norm_num [det,h,d]
  refine ⟨⟨entry 4 (-2) h, (entry_iff (by norm_num : (0:ℝ) < 4)).mpr
    ⟨by norm_num,hd,?_,rfl⟩⟩, hd, ?_⟩
  · rw [entry, ite_eq_right hh.not_ge]
    have hs := Real.sqrt_nonneg (det 4 (-2) h)
    apply (div_le_iff₀ (by linarith : 0 < -(-2) + Real.sqrt (det 4 (-2) h))).mpr
    linarith [show h ≤ 2 by norm_num [h,d]]
  · rw [abs_of_pos (show 0 < 4*h by linarith)]
    norm_num [det,h,d]

end TriOctagon.StackContact
