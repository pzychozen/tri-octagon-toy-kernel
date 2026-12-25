module

public import TriOctagon.M2Germ
public import TriOctagon.FlipResult

/-! Uniform first-derivative control on a nonnegative box implies the
size and both slope bounds required by Flip.Normal on its shrinking window. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open Set Filter Topology

theorem odd_derivative {f : ℝ → ℝ} {a d : ℝ} (ho : ∀ t, f (-t) = -f t)
    (hd : HasDerivAt f d a) : HasDerivAt f d (-a) := by
  have hm : HasDerivAt (fun t : ℝ => -t) (-1) (-a) := (hasDerivAt_id' (-a)).neg
  have hv : HasDerivAt f d (-(-a)) := by rw [neg_neg]; exact hd
  have hx := (hv.comp (-a) hm).neg
  have he : -(f ∘ (fun t : ℝ => -t)) = f := by funext t; simp [ho]
  simpa only [he,mul_neg_one,neg_neg] using hx

theorem bound_from_slope {f : ℝ → ℝ} {a c s B : ℝ} (ha : 0 ≤ a)
    (hz : f 0 = 0)
    (h : ∀ t ∈ Icc 0 a, DifferentiableAt ℝ f t ∧
      |deriv f t - (-1-s+3*c*t^2)| ≤ B) :
    |f a + a - a*(c*a^2-s)| ≤ a*B := by
  let R (t : ℝ) := f t + t - t*(c*t^2-s)
  let D (t : ℝ) := deriv f t - (-1-s+3*c*t^2)
  have hd (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt R (D t) t := by
    have hi := hasDerivAt_id' t
    have hh := ((h t ht).1.hasDerivAt.fun_add hi).fun_sub
      (hi.fun_mul (((hi.fun_pow 2).const_mul c).sub_const s))
    unfold R D
    convert hh using 1
    norm_num
    ring
  have hb (t : ℝ) (ht : t ∈ Ico 0 a) : ‖D t‖ ≤ B := by
    rw [Real.norm_eq_abs]
    exact (h t (Ico_subset_Icc_self ht)).2
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f:=R) (f':=D)
    (fun t ht => (hd t ht).hasDerivWithinAt) hb a (right_mem_Icc.mpr ha)
  simpa [R,hz,Real.norm_eq_abs,mul_comm B] using hm

theorem normal_from_box {f : ℝ → ℝ → ℝ} {c σ K : ℝ}
    (hc : 0 < c) (hs : 0 < σ) (hk : 0 ≤ K) (ho : ∀ μ t, f μ (-t) = -f μ t)
    (hb : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), 0 ≤ p.1 → 0 ≤ p.2 →
      DifferentiableAt ℝ (f p.1) p.2 ∧
      |deriv (f p.1) p.2 - (-1-σ*p.1+3*c*p.2^2)| ≤ K*(p.1^2+p.2^4)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0, Flip.Normal (f μ) c (σ*μ) (C*μ^2) := by
  let C := K*(1+(2*σ/c)^2)
  let r (μ : ℝ) := √(2*(σ*μ)/c)
  obtain ⟨δ,hδ,hbox⟩ := Metric.eventually_nhds_iff.mp hb
  have hr : Tendsto r (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt r 0 := by unfold r; fun_prop
    simpa [r] using hh.tendsto
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds,
    (hr.eventually (gt_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds] with μ hm hμ hu
  have hp : 0 < μ := hm
  have he : r μ ^ 4 = (2*σ/c)^2*μ^2 := by
    unfold r
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
    ring
  have H (t : ℝ) (ht : t ∈ Icc 0 (r μ)) :
      DifferentiableAt ℝ (f μ) t ∧
      |deriv (f μ) t - (-1-σ*μ+3*c*t^2)| ≤ C*μ^2 := by
    have hd : dist (μ,t) ((0:ℝ),(0:ℝ)) < δ := by
      simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hp,abs_of_nonneg ht.1]
      exact max_lt hμ (ht.2.trans_lt hu)
    obtain ⟨hd',hb'⟩ := hbox hd hp.le ht.1
    refine ⟨hd',hb'.trans ?_⟩
    change K*(μ^2+t^4) ≤ C*μ^2
    calc
      _ ≤ K*(μ^2+r μ^4) := mul_le_mul_of_nonneg_left
        (add_le_add_right (pow_le_pow_left₀ ht.1 ht.2 4) _) hk
      _ = _ := by rw [he]; unfold C; ring
  have hs' : Flip.window c (σ*μ) ⊆ Icc 0 (r μ) :=
    Icc_subset_Icc (Real.sqrt_nonneg _) le_rfl
  have hz : f μ 0 = 0 := by
    have h := ho μ 0
    rw [neg_zero] at h
    linarith
  refine ⟨fun t ht => (H t (hs' ht)).1.continuousAt.continuousWithinAt,
    fun t _ => ho μ t,?_,?_⟩
  · intro t ht
    have hv := hs' ht
    exact bound_from_slope hv.1 hz (fun s h => H s ⟨h.1,h.2.trans hv.2⟩)
  · intro t ht
    obtain ⟨hd,hb'⟩ := H t (hs' ht)
    exact ⟨_,hd.hasDerivAt,odd_derivative (ho μ) hd.hasDerivAt,hb'⟩

end TriOctagon.M2Series
