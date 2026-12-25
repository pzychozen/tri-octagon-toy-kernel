module

public import TriOctagon.ABCScale
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A fourth-order remainder for the local multiplier. Signed amplitude
reversal removes the linear and cubic terms. Successive segment estimates
need only four derivatives at the origin and local third derivatives. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Set
open Strip (V)
open scoped ContDiff

variable {f g r : ℝ → ℝ} {c K : ℝ}

theorem rate_step (n : ℕ) (hK : 0 ≤ K)
    (hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (g t) t)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → ‖g t‖ ≤ K * t^n) :
    ∀ᶠ a in 𝓝 (0:ℝ), 0 ≤ a → ‖f a - f 0‖ ≤ K * a^(n+1) := by
  obtain ⟨δ,hδ,hbox⟩ := Metric.eventually_nhds_iff.mp (hd.and hb)
  filter_upwards [gt_mem_nhds hδ] with a ha h
  have he (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivAt f (g t) t ∧ ‖g t‖ ≤ K * a^n := by
    obtain ⟨hh,hf⟩ := hbox (y:=t) (by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans_lt ha)
    exact ⟨hh,(hf ht.1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 n) hK)⟩
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (f:=f) (f':=g)
    (fun t ht => (he t ht).1.hasDerivWithinAt)
    (fun t ht => (he t (Ico_subset_Icc_self ht)).2) a (right_mem_Icc.mpr h)
  simpa [pow_succ,mul_assoc] using hm

theorem rate_slope_zero (he : ∀ᶠ a in 𝓝 (0:ℝ), f (-a) = f a) :
    deriv f 0 = 0 ∧ deriv (deriv (deriv f)) 0 = 0 := by
  have odd (p : ℝ → ℝ) (hp : (fun a => p (-a)) =ᶠ[𝓝 0] p) :
      (fun a => deriv p (-a)) =ᶠ[𝓝 0] -deriv p := by
    filter_upwards [hp.deriv] with a ha
    rw [deriv_comp_neg] at ha
    change deriv p (-a) = -deriv p a
    linarith only [ha]
  have hz {p : ℝ → ℝ} (hp : (fun a => p (-a)) =ᶠ[𝓝 0] -p) : p 0 = 0 := by
    have h := hp.self_of_nhds
    simp only [neg_zero,Pi.neg_apply] at h
    linarith
  have h₁ := odd _ he
  refine ⟨hz h₁, hz (odd _ ?_)⟩
  filter_upwards [h₁.deriv] with a ha
  rw [deriv_comp_neg,deriv.neg] at ha
  exact neg_injective ha

theorem rate_deriv (hf : ContDiffAt ℝ ∞ f 0) :
    ∀ᶠ a in 𝓝 (0:ℝ), HasDerivAt f (deriv f a) a :=
  ((hf.of_le (m:=1) (by simp)).eventually (by simp)).mono
    fun _ ha => (ha.differentiableAt one_ne_zero).hasDerivAt

theorem even_quartic (hr : ContDiffAt ℝ ∞ r 0) (h₀ : r 0 = 1)
    (he : ∀ᶠ a in 𝓝 (0:ℝ), r (-a) = r a) :
    ∃ K : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), |r a - 1 - deriv (deriv r) 0 / 2*a^2| ≤ K*a^4 := by
  have h₁ : ContDiffAt ℝ ∞ (deriv r) 0 := hr.derivWithin (by simp)
  have h₂ : ContDiffAt ℝ ∞ (deriv (deriv r)) 0 := h₁.derivWithin (by simp)
  have h₃ : ContDiffAt ℝ 1 (deriv (deriv (deriv r))) 0 := h₂.derivWithin (by simp)
  obtain ⟨K,hK,hb⟩ := (h₃.differentiableAt one_ne_zero).isBigO_sub.exists_nonneg
  obtain ⟨hz,ht⟩ := rate_slope_zero he
  have hd₂ := rate_step 1 hK (rate_deriv h₂) (by
    filter_upwards [hb.bound] with t h hp
    simpa only [ht,sub_zero,pow_one,Real.norm_eq_abs t,abs_of_nonneg hp] using h)
  let D := deriv (deriv r) 0
  have hd₁ := rate_step 2 hK (f:=fun t => deriv r t - D*t)
    (g:=fun t => deriv (deriv r) t - D) (by
      filter_upwards [rate_deriv h₁] with t h
      simpa only [mul_one] using! h.sub ((hasDerivAt_id' t).const_mul D)) hd₂
  have hd := rate_step 3 hK (f:=fun t => r t - D/2*t^2) (g:=fun t => deriv r t - D*t) (by
    filter_upwards [rate_deriv hr] with t h
    have H : HasDerivAt (fun t => D/2*t^2) (D*t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (D/2) using 1
      norm_num
      ring
    exact h.sub H) (by simpa only [hz,mul_zero,sub_zero] using hd₁)
  refine ⟨K,?_⟩
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with a h ha
  simpa only [D,Real.norm_eq_abs,h₀,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    sub_right_comm (r a) _ 1] using h (show 0 < a from ha).le

theorem even_rate (hr : ContDiffAt ℝ ∞ r 0) (h₀ : r 0 = 1)
    (he : ∀ᶠ a in 𝓝 (0:ℝ), r (-a) = r a)
    (hl : Tendsto (fun a => (r a - 1)/a^2) (𝓝[>] 0) (𝓝 c)) :
    ∃ K : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), |r a - 1 - c*a^2| ≤ K*a^4 := by
  obtain ⟨K,hK⟩ := even_quartic hr h₀ he
  let d := deriv (deriv r) 0 / 2
  have hz : Tendsto (fun a : ℝ => K*a^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hi.pow 2).const_mul K
  have ht : Tendsto (fun a => (r a-1)/a^2-d) (𝓝[>] 0) (𝓝 0) := by
    have hh : ∀ᶠ a in 𝓝[>] (0:ℝ), |(r a-1)/a^2-d| ≤ K*a^2 := by
      filter_upwards [hK,self_mem_nhdsWithin] with a h ha
      have hp : 0 < a := ha
      rw [div_sub' (by positivity),abs_div,abs_of_nonneg (sq_nonneg a),
        div_le_iff₀ (sq_pos_of_pos hp)]
      rw [mul_comm (a^2) d, mul_assoc, ← pow_add]; exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hz.neg) hz
    · exact hh.mono fun _ h => (abs_le.mp h).1
    · exact hh.mono fun _ h => (abs_le.mp h).2
  have hc : c = d := sub_eq_zero.mp (tendsto_nhds_unique (hl.sub_const d) ht)
  rw [hc]
  exact ⟨K,hK⟩

theorem Germ.mult_error {u : U} {s : ℝ → V} (hs : Germ u s) (hu : Host u)
    {b : ℝ → ℝ} (hb : PositiveLift s b) {r : ℝ → ℝ}
    (hr : ContDiffAt ℝ ∞ r 0) (h₀ : r 0 = 1) (he : ∀ᶠ a in 𝓝 (0:ℝ), r (-a) = r a)
    (hl : Tendsto (fun a => (r a - 1)/a^2) (𝓝[>] 0) (𝓝 (-2*val u FlipJet.c))) :
    ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] (0:ℝ),
      |(r (b μ))^2 - (1-4*slope u*μ)| ≤ K*μ^2 := by
  let C := val u FlipJet.c
  let σ := slope u
  let m := σ / C
  have hc : 0 < C := lt_trans (by norm_num) (FlipJet.coefficient_real hu).2.2.1
  have hcm : C * m = σ := mul_div_cancel₀ _ hc.ne'
  have hsq : Tendsto (fun a => (r a ^ 2 - 1)/a^2) (𝓝[>] 0) (𝓝 (-4*C)) := by
    have h := hl.mul ((hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_const 1)
    rw [h₀,show -2*val u FlipJet.c*(1+1) = -4*C by unfold C; ring] at h
    apply h.congr'
    exact Eventually.of_forall fun a => by simp only [div_mul_eq_mul_div]; ring
  obtain ⟨K,hK⟩ := even_rate (r:=fun a => r a ^ 2) (hr.pow 2) (by simp [h₀])
    (he.mono fun a ha => by rw [ha]) hsq
  obtain ⟨L,hL⟩ := hs.scale_error hu hb
  refine ⟨|K| * (m+1)^2 + 4*C*L,?_⟩
  filter_upwards [hb.tends.eventually hK,hL,self_mem_nhdsWithin,
    (hs.amplitude hu hb).eventually (gt_mem_nhds (lt_add_one m))] with μ hk hl hμ hp
  have hq : b μ ^ 2 ≤ (m+1)*μ := ((div_lt_iff₀ (show 0 < μ from hμ)).mp hp).le
  have ha : K*b μ ^ 4 ≤ |K| * (m+1)^2*μ^2 := by
    calc
      _ ≤ |K| * b μ ^ 4 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |K| * (b μ ^ 2)^2 := by ring
      _ ≤ |K| * ((m+1)*μ)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg _) hq 2) (abs_nonneg _)
      _ = _ := by ring
  have hh : r (b μ)^2 - (1-4*σ*μ) =
      (r (b μ)^2 - 1 - -4*C*(b μ)^2) - 4*C*((b μ)^2 - m*μ) := by
    linear_combination -4 * μ * hcm
  change |r (b μ)^2 - (1-4*σ*μ)| ≤ _
  rw [hh,add_mul]
  apply (abs_sub _ _).trans
  refine add_le_add (hk.trans ha) ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 4*C by positivity),mul_assoc (4*C)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end TriOctagon.ABC
