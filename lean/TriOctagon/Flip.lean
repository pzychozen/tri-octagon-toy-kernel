module

public import TriOctagon.StripLimit

/-! Scalar G/M2 after center reduction. Size and slope remainders
are stated independently on a shrinking shell. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Flip
open Set Filter Topology

theorem crossing {m₁ m₂ : ℝ} (hp : 0 < m₂) (hm : m₂ < m₁) (μ : ℝ) :
    (1-9*((1+1/m₁)/9+μ))*m₁ = -(1+9*m₁*μ) ∧
    (1-9*((1+1/m₁)/9))*m₂ = -m₂/m₁ ∧ -m₂/m₁ ∈ Ioo (-1) 0 := by
  have ha := hp.trans hm
  refine ⟨?_,?_,(lt_div_iff₀ ha).mpr (by linarith),(div_lt_iff₀ ha).mpr (by linarith)⟩ <;>
    field_simp <;> ring

def window (c t : ℝ) := Icc (Real.sqrt (t/(2*c))) (Real.sqrt (2*t/c))

structure Normal (f : ℝ → ℝ) (c t B : ℝ) : Prop where
  smooth : ContinuousOn f (window c t)
  odd : ∀ a ∈ window c t, f (-a) = -f a
  size : ∀ a ∈ window c t, |f a + a - a*(c*a^2-t)| ≤ a*B
  slope : ∀ a ∈ window c t, ∃ d, HasDerivAt f d a ∧ HasDerivAt f d (-a) ∧
    |d - (-1-t+3*c*a^2)| ≤ B

/-- t = σ μ and B = K μ². The attracting multiplier is measured at
the cycle. The persistent host has a different multiplier. -/
theorem onset {f : ℝ → ℝ} {c t B : ℝ} (hc : 0 < c) (ht : 0 < t) (hp : 0 ≤ B)
    (hb : 4*B ≤ t) (hs : 3*t < 1) (h : Normal f c t B) :
    ∃ a ∈ window c t, 0 < a ∧ f a = -a ∧ f (-a) = a ∧ |a^2-t/c| ≤ B/c ∧
    ∃ ρ : ℝ, HasDerivAt (f ∘ f) ρ a ∧ HasDerivAt (f ∘ f) ρ (-a) ∧
      0 < ρ ∧ ρ < 1 ∧ |ρ-(1-4*t)| ≤ 8*B+9*t^2 ∧
      (∀ᶠ y in 𝓝 a, Tendsto (fun n : ℕ => (f ∘ f)^[n] y) atTop (𝓝 a)) ∧
      (∀ᶠ y in 𝓝 (-a), Tendsto (fun n : ℕ => (f ∘ f)^[n] y) atTop (𝓝 (-a))) := by
  let l := Real.sqrt (t/(2*c))
  let r := Real.sqrt (2*t/c)
  have hl : 0 < l := by unfold l; positivity
  have hlr : l ≤ r := Real.sqrt_le_sqrt (by field_simp; linarith)
  have hi : l ∈ window c t := ⟨le_rfl,hlr⟩
  have hj : r ∈ window c t := ⟨hlr,le_rfl⟩
  have he : c*l^2 = t/2 := by
    unfold l; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hg : c*r^2 = 2*t := by
    unfold r; rw [Real.sq_sqrt (by positivity)]; field_simp
  have hsign : (0:ℝ) ∈ Icc (f l+l) (f r+r) := by
    have h1 := (abs_le.mp (h.size l hi)).2
    have h2 := (abs_le.mp (h.size r hj)).1
    rw [he] at h1
    rw [hg] at h2
    exact ⟨by linarith only [h1,mul_le_mul_of_nonneg_left (show B ≤ t/2 by linarith) hl.le],
      by linarith only [h2,mul_le_mul_of_nonneg_left (show B ≤ t by linarith) (hl.le.trans hlr)]⟩
  obtain ⟨a,ha,ha₀⟩ := intermediate_value_Icc hlr (h.smooth.add (continuousOn_id' _)) hsign
  have ha' : 0 < a := hl.trans_le ha.1
  have ha₁ : f a = -a := eq_neg_of_add_eq_zero_left ha₀
  have ha₂ : f (-a) = a := by rw [h.odd a ha,ha₁,neg_neg]
  have hca : |c*a^2-t| ≤ B := by
    have hc' := h.size a ha
    rw [ha₁,neg_add_cancel,zero_sub,abs_neg,abs_mul,abs_of_pos ha'] at hc'
    exact le_of_mul_le_mul_left hc' ha'
  obtain ⟨d,hd,hd',hd₀⟩ := h.slope a ha
  obtain ⟨hca₁,hca₂⟩ := abs_le.mp hca
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd₀
  have hd₃ : 0 < d+1 := by linarith
  have hd₄ : d+1 ≤ 3*t := by linarith
  have hneg : d < 0 := by linarith
  have hn : 0 < d*d := mul_pos_of_neg_of_neg hneg hneg
  have hm : d*d < 1 := by nlinarith
  have hu : HasDerivAt (f ∘ f) (d*d) a :=
    (show HasDerivAt f d (f a) by rw [ha₁]; exact hd').comp a hd
  have hv : HasDerivAt (f ∘ f) (d*d) (-a) :=
    (show HasDerivAt f d (f (-a)) by rw [ha₂]; exact hd).comp (-a) hd'
  refine ⟨a,ha,ha',ha₁,ha₂,?_,d*d,hu,hv,hn,hm,?_,?_,?_⟩
  · rw [← mul_le_mul_iff_right₀ hc,mul_div_cancel₀ _ hc.ne',← abs_of_pos hc,
      ← abs_mul,abs_of_pos hc,mul_sub,mul_div_cancel₀ _ hc.ne']
    exact hca
  · have hs' := pow_le_pow_left₀ hd₃.le hd₄ 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (d+1)],by nlinarith⟩
  · exact Strip.attracts (by simp [ha₁,ha₂]) hu.hasFDerivAt
      (by simpa [Real.norm_eq_abs,abs_of_pos hn] using hm)
  · exact Strip.attracts (by simp [ha₁,ha₂]) hv.hasFDerivAt
      (by simpa [Real.norm_eq_abs,abs_of_pos hn] using hm)

theorem small {f : ℝ → ℝ → ℝ} {σ c K : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hk : 0 ≤ K)
    (h : ∀ᶠ μ : ℝ in 𝓝[>] 0, Normal (f μ) c (σ*μ) (K*μ^2)) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0, ∃ a > 0, f μ a = -a ∧ f μ (-a) = a ∧
      |a^2 - σ*μ/c| ≤ K*μ^2/c ∧ ∃ ρ : ℝ, HasDerivAt (f μ ∘ f μ) ρ a ∧ 0 < ρ ∧ ρ < 1 ∧
      |ρ-(1-4*σ*μ)| ≤ (8*K+9*σ^2)*μ^2 ∧
      ∀ᶠ y in 𝓝 a, Tendsto (fun n : ℕ => (f μ ∘ f μ)^[n] y) atTop (𝓝 a) := by
  have h₁ : ∀ᶠ μ : ℝ in 𝓝[>] 0, 4*K*μ < σ :=
    (continuousWithinAt_const.mul continuousWithinAt_id).eventually
      (gt_mem_nhds (show 4*K*(0:ℝ) < σ by simpa))
  have h₂ : ∀ᶠ μ : ℝ in 𝓝[>] 0, 3*σ*μ < 1 :=
    (continuousWithinAt_const.mul continuousWithinAt_id).eventually
      (gt_mem_nhds (show 3*σ*(0:ℝ) < 1 by simp))
  filter_upwards [h,h₁,h₂,self_mem_nhdsWithin] with μ hm h₃ h₄ hμ
  change 0 < μ at hμ
  obtain ⟨a,_,ha,hf,hf',hb,ρ,hρ,_,hl,hu,he,ht,_⟩ :=
    onset hc (mul_pos hσ hμ) (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right h₃.le hμ.le])
      (by linarith) hm
  exact ⟨a,ha,hf,hf',hb,ρ,hρ,hl,hu,by convert he using 2 <;> ring,ht⟩

end TriOctagon.Flip
