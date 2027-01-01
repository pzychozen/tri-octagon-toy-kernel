import CycleBoxes

/-! A scale- and rotation-independent sign separating the roots.
This applies to a full region of labelled triangles, not just to retracing. -/
noncomputable section
namespace TriOctagon.CycleSign
open Readouts VesicaOrigins CycleBoxes Symmetry

def edge (x : Triad) := x 0 - x 2
def Narrow (x : Triad) := 2*‖x 0 - x 1‖ < ‖edge x‖
def tag (x : Triad) (p : ℂ) := ((p - Graph.mean x) / edge x).im

theorem clear_narrow {x : Triad} (h : Clear x) : Narrow x := by
  have s (r : ℝ) (hr : |r| ≤ 1/10) : r*r ≤ 1/100 := by
    nlinarith only [abs_le.mp hr]
  have a := s _ h.1
  have b := s _ h.2.1
  have c := h.2.2
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [mul_pow,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [edge,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith only [a,b,c,sq_nonneg ((x 0).im-(x 2).im)]

theorem rotated {x : Triad} (h : Narrow x) {c : ℂ} (hc : ‖c‖ = 1) :
    Narrow (rotate c x) := by
  simpa only [Narrow,edge,rotate,← mul_sub,norm_mul,hc,one_mul] using h

theorem mirrored {x : Triad} (h : Narrow x) : Narrow (mirror x) := by
  simpa only [Narrow,edge,mirror,← map_sub,Complex.norm_conj] using h

variable {x : Triad} {p q : ℂ}
theorem long_edge (h : Narrow x) : edge x ≠ 0 := by
  exact norm_pos_iff.mp ((by positivity : 0 ≤ 2*‖x 0 - x 1‖).trans_lt h)

theorem distinct (h : Narrow x) : ¬ equisided x := by
  intro e
  have eq : ‖x 0 - x 1‖^2 = ‖edge x‖^2 := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
    exact e.1
  unfold Narrow at h
  nlinarith only [eq,h,norm_nonneg (x 0 - x 1),norm_nonneg (edge x)]

theorem root (hp : optimal x p) : (p - Graph.mean x)^2 = delta x := by
  have h := (all_roots x p).mpr ((classify x p).mp hp).2
  rwa [complete,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),sub_eq_zero] at h

theorem nonzero (h : Narrow x) (hp : optimal x p) : tag x p ≠ 0 := by
  let r := (x 0 - x 1) / edge x
  let w := (p - Graph.mean x) / edge x
  have e := long_edge h
  have hr : ‖r‖ < 1/2 := by
    rw [show r = _ from rfl,norm_div,div_lt_iff₀ (norm_pos_iff.mpr e)]
    unfold Narrow at h
    linarith
  have hbound : r.im * r.im < 1/4 := by
    have hr' := (Complex.abs_im_le_norm r).trans_lt hr
    nlinarith only [abs_lt.mp hr']
  have eq : 9 * w^2 = -2 * (r^2+1-r) := by
    unfold w r
    rw [div_pow,root hp,delta_sides,show x 0-x 2 = edge x from rfl]
    field_simp
  intro hz
  change w.im = 0 at hz
  have er := congrArg Complex.re eq
  norm_num [sq,hz] at er
  nlinarith only [hbound,er,sq_nonneg (2*r.re-1),sq_nonneg w.re]

theorem opposite (hp : optimal x p) (hq : optimal x q) (h : p ≠ q) :
    tag x q = -tag x p := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root hq).trans (root hp).symm) with a|a
  · exact False.elim (h (by linear_combination -a))
  · rw [tag,tag,a,neg_div,Complex.neg_im]

def track (w : ℝ → Triad) (p : ℝ → ℂ) : Prop :=
  ContinuousOn p (Set.Icc 0 2) ∧ ∀ t ∈ Set.Icc (0:ℝ) 2, optimal (w t) (p t)

theorem returns (w : ℝ → Triad) (c : ContinuousOn w (Set.Icc 0 2))
    (hn : ∀ t ∈ Set.Icc (0:ℝ) 2, Narrow (w t)) (he : w 2 = w 0)
    (o : ℝ → ℂ) (ho : track w o) : o 2 = o 0 := by
  let f (t : ℝ) := tag (w t) (o t)
  have ne (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 2) : f t ≠ 0 :=
    nonzero (hn t ht) (ho.2 t ht)
  have hc (i : ZMod 3) : ContinuousOn (fun t => w t i) (Set.Icc (0:ℝ) 2) :=
    (continuous_apply i).comp_continuousOn c
  have hg : ContinuousOn (fun t => Graph.mean (w t)) (Set.Icc (0:ℝ) 2) := by
    unfold Graph.mean Graph.total
    exact (((hc 0).add (hc 1)).add (hc 2)).div_const _
  have hf : ContinuousOn f (Set.Icc (0:ℝ) 2) :=
    Complex.continuous_im.comp_continuousOn
      ((ho.1.sub hg).div ((hc 0).sub (hc 2)) (fun t ht => long_edge (hn t ht)))
  by_contra diff
  have neg : f 2 = - f 0 := by
    have h2 := ho.2 2 (by norm_num)
    rw [he] at h2
    change tag (w 2) (o 2) = _
    rw [he,opposite (ho.2 0 (by norm_num)) h2 (Ne.symm diff)]
  have hit : ∃ t ∈ Set.Icc (0:ℝ) 2, f t = 0 := by
    rcases le_total (f 0) 0 with l|l
    · exact intermediate_value_Icc (by norm_num) hf
        (show (0:ℝ) ∈ Set.Icc (f 0) (f 2) by constructor <;> linarith)
    · exact intermediate_value_Icc' (by norm_num) hf
        (show (0:ℝ) ∈ Set.Icc (f 2) (f 0) by constructor <;> linarith)
  obtain ⟨t,ht,ht'⟩ := hit
  exact ne t ht ht'

end TriOctagon.CycleSign
