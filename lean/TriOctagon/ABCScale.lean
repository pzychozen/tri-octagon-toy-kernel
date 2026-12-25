module

public import TriOctagon.ABCCycle

/-! The signed amplitude reverses the two members of the exchange pair.
Uniqueness makes the normalized correction even, so its leading error is
quadratic in amplitude. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Set
open Strip (V reflect)
open scoped ContDiff

variable {u : U} {s : ℝ → V}

theorem arc_negative (u : U) (a : ℝ) (x : V) :
    arcAt u (-a) x = reflect (arcAt u a x) := by
  funext i
  fin_cases i <;> norm_num [arcAt,BranchChart.reflect_coord]

theorem extended_even (u : U) (a : ℝ) : extended u (-a) = extended u a := by
  by_cases ha : a = 0
  · simp [ha]
  funext x i
  have he : numeratorAt u (-a,x) i =
      if i.val < 3 then numeratorAt u (a,x) i else -numeratorAt u (a,x) i := by
    simp only [numeratorAt,neg_sq,arc_negative,BranchChart.equivariant,
      BranchChart.reflect_coord]
    split <;> ring
  simp only [extended,ha,neg_eq_zero,↓reduceIte,he,power]
  by_cases hi : i.val < 3
  · simp [hi]
  · simp [hi]
    ring

theorem Germ.even (hs : Germ u s) : ∀ᶠ a in 𝓝 (0:ℝ), s (-a) = s a := by
  have hn : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  have hh := hs.smooth.continuousAt.tendsto
  rw [hs.base] at hh
  filter_upwards [(hn.prodMk_nhds hh).eventually hs.unique,hs.root] with a ha he
  apply ha
  rwa [extended_even]

theorem Germ.nu_deriv_zero (hs : Germ u s) :
    deriv (fun a => ν (s a)) 0 = 0 := by
  let f := fun a => ν (s a)
  have hd : HasDerivAt f (deriv f 0) 0 := (hs.smooth_nu.differentiableAt (by simp)).hasDerivAt
  have hm : HasDerivAt (fun a : ℝ => -a) (-1) 0 := (hasDerivAt_id' (0:ℝ)).neg
  have hf : HasDerivAt f (deriv f 0) (-0) := by rw [neg_zero]; exact hd
  have hn : HasDerivAt f (deriv f 0 * -1) 0 :=
    (hf.comp 0 hm).congr_of_eventuallyEq (hs.even.mono fun a ha => congrArg ν ha.symm)
  change deriv f 0 = 0
  linarith only [hd.unique hn]

theorem Germ.nu_error (hs : Germ u s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), |ν (s a) - ν (s 0)| ≤ C*a^2 := by
  let f := fun a => ν (s a)
  have hd : ContDiffAt ℝ 1 (deriv f) 0 := hs.smooth_nu.derivWithin (by simp)
  obtain ⟨C,hC,hb⟩ := (hd.differentiableAt one_ne_zero).isBigO_sub.exists_nonneg
  have hz : deriv f 0 = 0 := hs.nu_deriv_zero
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), ‖deriv f t‖ ≤ C * ‖t‖ := by
    simpa only [hz,sub_zero] using hb.bound
  have ha : ContDiffAt ℝ 1 f 0 := hs.smooth_nu.of_le (by simp)
  obtain ⟨δ,hδ,hbox⟩ := Metric.eventually_nhds_iff.mp (ht.and (ha.eventually (by simp)))
  refine ⟨C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with a ha hδ'
  have hp : 0 < a := ha
  have he (t : ℝ) (ht : t ∈ Icc 0 a) : ‖deriv f t‖ ≤ C*a ∧ DifferentiableAt ℝ f t := by
    obtain ⟨hh,hf⟩ := hbox (y:=t) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans_lt hδ')
    rw [Real.norm_eq_abs t,abs_of_nonneg ht.1] at hh
    exact ⟨hh.trans (mul_le_mul_of_nonneg_left ht.2 hC),hf.differentiableAt one_ne_zero⟩
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (f':=deriv f)
    (fun t ht => (he t ht).2.hasDerivAt.hasDerivWithinAt)
    (fun t ht => (he t (Ico_subset_Icc_self ht)).1) a (right_mem_Icc.mpr hp.le)
  simpa [f,Real.norm_eq_abs,pow_two,mul_assoc] using hm

theorem Germ.scale_error (hs : Germ u s) (hu : Host u) {b : ℝ → ℝ} (hb : PositiveLift s b) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0:ℝ),
      |b μ ^ 2 - (slope u / val u FlipJet.c)*μ| ≤ K*μ^2 := by
  let m := slope u / val u FlipJet.c
  have hn : 0 < ν (s 0) := by rw [hs.base]; exact centre_nu hu
  have he : m = (ν (s 0))⁻¹ := by rw [hs.base,jet_scale,inv_div]; rfl
  have hp : 0 < m := he ▸ inv_pos.mpr hn
  have hm : m * ν (s 0) = 1 := by rw [he,inv_mul_cancel₀ hn.ne']
  obtain ⟨C,hC,hb'⟩ := hs.nu_error
  refine ⟨m*C*(m+1)^2,?_⟩
  filter_upwards [hb.tends.eventually hb',hb.right,self_mem_nhdsWithin,
    (hs.amplitude hu hb).eventually (gt_mem_nhds (lt_add_one m))] with μ hn' hμ hp' hr
  have hq : b μ ^ 2 ≤ (m+1)*μ := ((div_lt_iff₀ (show 0 < μ from hp')).mp hr).le
  have hload : b μ ^ 2 * ν (s (b μ)) = μ := hμ
  have hf : b μ ^ 2 - m*μ = -(m*b μ ^ 2*(ν (s (b μ)) - ν (s 0))) := by
    linear_combination m * hload - b μ ^ 2 * hm
  change |b μ ^ 2 - m*μ| ≤ _
  rw [hf,abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ m*b μ ^ 2 by positivity)]
  calc
    _ ≤ m*b μ ^ 2 * (C*b μ ^ 2) := mul_le_mul_of_nonneg_left hn' (by positivity)
    _ = m*C*(b μ ^ 2)^2 := by ring
    _ ≤ m*C*((m+1)*μ)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) hq 2) (by positivity)
    _ = _ := by ring

end TriOctagon.ABC
