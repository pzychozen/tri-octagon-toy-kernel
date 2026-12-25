module

public import TriOctagon.PhaseScaleLimit
public import TriOctagon.M2Angles

/-! Remainder estimates for arbitrary shared phase strength through the fifth seed order. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse M2Series Real
variable {f : ℝ → ℝ} {a b c : ℝ}

theorem small : ∀ᶠ t in 𝓝 (0:ℝ), |t| ≤ 1 := by
  filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num),gt_mem_nhds (show (0:ℝ)<1 by norm_num)]
    with t h k using (abs_lt.mpr ⟨h,k⟩).le

theorem cosine (h : OddJ f a b c) :
    EvenJ (fun t => cos (f t)) 1 (-(a^2)/2) (a^4/24-a*b) := by
  let F x := cos x - (1 - x^2/2 + x^4/24)
  have he : ∀ᶠ x in 𝓝 (0:ℝ), |F x| ≤ |x|^6 := by
    filter_upwards [small] with x hx
    have m := Real.abs_cos_sub_sum_range_le hx 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at m
    convert m.trans (show |x|^6/720 ≤ |x|^6 by linarith [show 0 ≤ |x|^6 by positivity]) using 2
    unfold F; congr 1; ring
  obtain ⟨r,hr,H⟩ := bounded_error he
  have hv : EvenJ (fun t => F (f t)) 0 0 0 := by
    have L := h.limit
    obtain ⟨q,hq,Q⟩ := h
    refine ⟨_,((Bound.of_limit hq.limit).pow 6).mul (hr.comp L),?_⟩
    filter_upwards [Q,L.eventually H] with t ht hu
    rw [hu,ht]
    ring
  have hh := h.product h
  convert (((EvenJ.const 1).sub (hh.scale (1/2))).add ((hh.mul hh).scale (1/24))).add hv using 1
  · funext t; unfold F; ring
  all_goals ring

theorem sine (h : OddJ f a b c) :
    OddJ (fun t => sin (f t)) a (b-a^3/6) (c-a^2*b/2+a^5/120) := by
  let F x := sin x - (x - x^3/6 + x^5/120)
  have he : ∀ᶠ x in 𝓝 (0:ℝ), |F x| ≤ |x|^7 := by
    filter_upwards [small] with x hx
    have m := Real.abs_sin_sub_sum_range_le hx 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at m
    convert m.trans (show |x|^7/5040 ≤ |x|^7 by linarith [show 0 ≤ |x|^7 by positivity]) using 2
    unfold F; congr 1; ring
  obtain ⟨r,hr,H⟩ := bounded_error he
  have hv : OddJ (fun t => F (f t)) 0 0 0 := by
    have L := h.limit
    obtain ⟨q,hq,Q⟩ := h
    refine ⟨fun t => t^6*q t^7*r (f t),?_,?_⟩
    · refine ⟨_,((Bound.of_limit hq.limit).pow 7).mul (hr.comp L),?_⟩
      exact Eventually.of_forall fun t => by ring
    · filter_upwards [Q,L.eventually H] with t ht hu
      rw [hu,ht]; ring
  have hh := h.product h
  convert ((h.sub ((h.mul hh).scale (1/6))).add ((h.mul (hh.mul hh)).scale (1/120))).add hv using 1
  · funext t; unfold F; ring
  all_goals ring

end TriOctagon.PhaseScale
