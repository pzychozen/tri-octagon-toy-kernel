module

public import TriOctagon.Embedding
public import TriOctagon.Rays

/-! Enclosure of the complete filled shell, crossing measurements, and
the complex structure on each tangent plane. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Shell

def shellRadiusSq (w : ℝ) := w^2 * (13/12 - Real.sqrt 2/2)

/-- The centre c is measured from the host centroid. R is a squared radius. -/
def encloses (w : ℝ) (c : Point) (R : ℝ) :=
  ∀ x ∈ surface, distanceSq (w • (x-axis)) c ≤ R

theorem octagon_bound {u z : ℝ} (h : inOctagon u z) :
    u^2 + z^2 ≤ 1/4 + side^2/4 := by
  obtain ⟨hu,hz,hs⟩ := h
  rw [← sq_abs u,← sq_abs z]
  rcases le_total (|u|+|z|) (1/2) with h1|h1
  · nlinarith [sq_nonneg side,abs_nonneg u,abs_nonneg z]
  · have h2 := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hz)
    have h3 := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ (1+side)/2 + (|u|+|z|)-1 by linarith [side_bounds.1])
    nlinarith

theorem centered_radius (w : ℝ) (p : Panel) (u z : ℝ) :
    distanceSq (w • (panel p u z-axis)) 0 = w^2 * (1/12+u^2+z^2) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [panel,distanceSq,axis]
  · linear_combination w^2 * (1/12-u/2)^2 * h
  · linear_combination w^2/36 * h
  · linear_combination w^2 * (1/12+u/2)^2 * h

theorem radius_expression (w : ℝ) :
    shellRadiusSq w = w^2 * (1/12 + (1/4+side^2/4)) := by
  unfold shellRadiusSq side
  linear_combination -w^2/4 * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)

theorem centered_encloses (w : ℝ) : encloses w 0 (shellRadiusSq w) := by
  rintro _ ⟨p,u,z,h,rfl⟩
  rw [centered_radius,radius_expression,add_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (octagon_bound h) _) (sq_nonneg _)

/-- A balanced support of six seam endpoints suffices for the lower bound. -/
theorem enclosure_bound {w R : ℝ} {c : Point} (hc : encloses w c R) :
    shellRadiusSq w + distanceSq c 0 ≤ R := by
  let d (p : Panel) (z : ℝ) := distanceSq (w • (panel p (1/2) z-axis)) c
  have hp (p : Panel) : d p (side/2) + d p (-side/2) ≤ 2*R := by
    have ha : d p (side/2) ≤ R := hc _ ⟨p,_,_,corners_inside 4,rfl⟩
    have hb : d p (-side/2) ≤ R := hc _ ⟨p,_,_,corners_inside 3,rfl⟩
    linarith
  have hh : d 0 (side/2) + d 0 (-side/2) + (d 1 (side/2) + d 1 (-side/2)) +
      (d 2 (side/2) + d 2 (-side/2)) = 6 * (shellRadiusSq w + distanceSq c 0) := by
    rw [radius_expression]
    norm_num [d,panel,distanceSq,axis]
    linear_combination w^2/3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  linarith [hp 0,hp 1,hp 2]

theorem unique_enclosure (w : ℝ) :
    encloses w 0 (shellRadiusSq w) ∧
    ∀ c R, encloses w c R → shellRadiusSq w ≤ R ∧ (R = shellRadiusSq w → c = 0) := by
  refine ⟨centered_encloses w,fun c R hc => ?_⟩
  have hh := enclosure_bound hc
  simp only [distanceSq,Prod.fst_zero,Prod.snd_zero,sub_zero] at hh
  have h1 := sq_nonneg c.1
  have h2 := sq_nonneg c.2.1
  have h3 := sq_nonneg c.2.2
  refine ⟨by linarith,fun h => ?_⟩
  ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> nlinarith

def J (p : Panel) (v : Point) : Point := cross (normal p) v

theorem J_decode (p : Panel) (w : ℂ) : J p (decode p w) = decode p (Complex.I*w) := by
  simp [J,decode,tangent,cross,ez,normal_horizontal,Prod.ext_iff]
  refine ⟨?_,?_,?_⟩
  · ring
  · ring
  · linear_combination w.re * normal_unit p

theorem J_skew (p : Panel) (u v : Point) : dot (J p u) v = -dot u (J p v) := by
  simp only [J,cross,dot]
  ring

theorem J_square {p : Panel} {v : Point} (hv : dot v (normal p) = 0) :
    J p (J p v) = -v := by
  have he := (decode_encode_iff p v).mpr hv
  calc
    _ = J p (J p (decode p (encode p v))) := by rw [he]
    _ = -decode p (encode p v) := by
      rw [J_decode,J_decode,← mul_assoc,Complex.I_mul_I]
      simp [decode]
    _ = -v := by rw [he]

abbrev TangentBundle := {v : Panel → Point // ∀ p, dot (v p) (normal p) = 0}

def tangentEquiv : (Panel → ℂ) ≃ TangentBundle where
  toFun z := ⟨fun p => decode p (z p),fun p => tangent_decode p (z p)⟩
  invFun v p := encode p (v.val p)
  left_inv z := funext fun p => encode_decode p (z p)
  right_inv v := Subtype.ext (funext fun p => (decode_encode_iff _ _).mpr (v.property p))

theorem bundle_intertwine (z : Panel → ℂ) :
    (tangentEquiv (fun p => Complex.I*z p)).val =
      fun p => J p ((tangentEquiv z).val p) := funext fun p => (J_decode p (z p)).symm

theorem bundle_isometry (z w : Panel → ℂ) :
    (∑ p, distanceSq ((tangentEquiv z).val p) ((tangentEquiv w).val p)) =
      ∑ p, Complex.normSq (z p-w p) := by
  apply Finset.sum_congr rfl
  intro p _
  change distanceSq (decode p (z p)) (decode p (w p)) = _
  have he : decode p (z p) - decode p (w p) = decode p (z p-w p) := by
    simp [decode,sub_mul]
  have h : ∀ x y : Point, distanceSq x y = dot (x-y) (x-y) := by
    intro x y
    simp [distanceSq,dot,sq]
  rw [h,he,decode_dot,Complex.normSq_apply]

end TriOctagon.Shell

namespace TriOctagon.Meetings

theorem crossing_units {w : ℝ} (hw : 0 < w) {p d : Boundary.Point}
    (hf : Boundary.Frame w p d) (l : Label) :
    let atRay (t : ℝ) := Boundary.along p d (t*w/2)
    let later := {t | event 0 < t ∧ Meets l t}
    IsLeast later (event 1) ∧ IsGreatest later (event 2) ∧
    Boundary.distance (atRay (event 1)) (atRay (-event 1)) = w ∧
    Boundary.distance (atRay (event 2)) (atRay (event 0)) = w ∧
    Boundary.distance (atRay (-event 2)) (atRay (-event 0)) = w := by
  obtain ⟨h0,h1,h2⟩ := Boundary.event_order hw
  obtain ⟨e0,e1,e2⟩ := physical_offsets w
  have ha := Boundary.lengths hf (h0.trans h1).le h1.le
  have hb := Boundary.lengths hf ((h0.trans h1).trans h2).le (h1.trans h2).le
  refine ⟨(first_last l).1,(first_last l).2,?_⟩
  dsimp only
  simp only [neg_mul,neg_div,e0,e1,e2,ha.1,hb.2.1,hb.2.2,
    (Boundary.event_A_lengths w).1,(Boundary.event_B_lengths w).2.1,and_self]

end TriOctagon.Meetings
