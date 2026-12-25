module

public import TriOctagon.AngularResidual

/-!
# CREDIT-01. A strict witness and a positive-width credit window

Time in the residual is the comparison angle. The power curve and native
energy use original time. All signs refer to the sum over both ports.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NativeCredit

open Real Set Filter Topology AngularResidual
open scoped RealInnerProductSpace

def threshold (C₁ C₂ D : ℝ) :=
  max 1 (max (4*C₁/D) (√(4*C₂/D)))

theorem allocation {C₁ C₂ D κ : ℝ} (hD : 0 < D) (hk : threshold C₁ C₂ D ≤ κ) :
    C₁/κ + C₂/κ^2 ≤ D/2 := by
  obtain ⟨h,h₁,h₂⟩ := (show 1 ≤ κ ∧ 4*C₁/D ≤ κ ∧ √(4*C₂/D) ≤ κ by
    simpa [threshold] using hk)
  have hp : 0 < κ := by linarith
  have he : C₁/κ ≤ D/4 := by
    rw [div_le_iff₀ hp]
    linarith [(div_le_iff₀ hD).mp h₁]
  have hf : C₂/κ^2 ≤ D/4 := by
    rw [div_le_iff₀ (pow_pos hp 2)]
    linarith [(div_le_iff₀ hD).mp (sqrt_le_iff.mp h₂).2]
  linarith

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem witness {a b κ D c A M : ℝ} (w : Window E a b κ) (f f₀ y y₀ : H)
    (hD : 0 < D) (hc : 0 ≤ c)
    (href : ⟪f₀,y₀⟫ = -D)
    (hdrive : ‖f-f₀‖ ≤ A/κ^2) (hy : ‖y‖ ≤ M)
    (hadj : ‖y-y₀‖ ≤ c*‖w.v (3*π/2)‖)
    (hk : threshold (3*a*c*‖f₀‖) (A*M + b*(3*π/2)^3/3*c*‖f₀‖) D ≤ κ) :
    ⟪f,y⟫ ≤ -D/2 := by
  have he := budget w (show 3*π/2 ∈ Icc 0 (2*π) from ⟨by positivity,by linarith [pi_pos]⟩)
  rw [three] at he
  have h₁ := (real_inner_le_norm (f-f₀) y).trans (mul_le_mul hdrive hy
    (norm_nonneg _) ((norm_nonneg _).trans hdrive))
  have h₂ := (real_inner_le_norm f₀ (y-y₀)).trans
    (mul_le_mul_of_nonneg_left (hadj.trans (mul_le_mul_of_nonneg_left he hc)) (norm_nonneg _))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right,href] at h₂
  linear_combination h₁ + h₂ + allocation hD hk

theorem launch {f : ℝ → ℝ} {c : ℝ} (m : ℕ) (hc : 0 < c)
    (h : Tendsto (fun t => f t / t^m) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t := by
  filter_upwards [h.eventually (lt_mem_nhds hc),self_mem_nhdsWithin] with t ht hp
  exact (div_pos_iff_of_pos_right (pow_pos (show 0 < t from hp) m)).mp ht

theorem credit {P H : ℝ → ℝ} {t C : ℝ} (ht : 0 < t) (hc : 0 < C)
    (hp : ContinuousAt P t) (hw : P t ≤ -C/2) (hh : ∀ s, HasDerivAt H (-P s) s) :
    ∃ r ∈ Ioo 0 (t/4), (∀ s ∈ Icc (t-r) (t+r), P s ≤ -C/4) ∧
      C*r/2 ≤ H (t+r) - H (t-r) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (hp.eventually (gt_mem_nhds (show P t < -C/4 by linarith)))
  let r := min (δ/2) (t/8)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r < t/4 := (min_le_right _ _).trans_lt (by linarith)
  have hr₂ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hu (s : ℝ) (hs : s ∈ Icc (t-r) (t+r)) : P s ≤ -C/4 := by
    exact le_of_lt (h (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2]))
  refine ⟨r,⟨hr,hr₁⟩,hu,?_⟩
  have hc' : Continuous H := continuous_iff_continuousAt.mpr fun s => (hh s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope H (fun s => -P s)
    (show t-r < t+r by linarith) hc'.continuousOn (fun s _ => hh s)
  have hs' := (eq_div_iff (show t+r-(t-r) ≠ 0 by linarith)).mp he
  nlinarith [hu s (Ioo_subset_Icc_self hs)]

theorem same_path {P N R W : ℝ → ℝ} {η D κ T p r q : ℝ}
    (hη : 0 < η) (hD : 0 < D) (hk : 0 < κ) (hT : 0 < T)
    (hp : 0 < p) (hr : 0 < r) (hq : 0 < q)
    (h₁ : Tendsto (fun t => P t / t^1) (𝓝[>] 0) (𝓝 p))
    (h₂ : Tendsto (fun t => R t / t^4) (𝓝[>] 0) (𝓝 r))
    (h₃ : Tendsto (fun t => W t / t^3) (𝓝[>] 0) (𝓝 q))
    (hP : ContinuousAt P (T/κ)) (hN : ∀ s, HasDerivAt N (-P s) s)
    {Q : ℝ} (hconvert : P (T/κ) = η^2/κ * Q) (hw : Q ≤ -D/2) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), s < T/κ/4 ∧ 0 < P s ∧ 0 < R s ∧ 0 < W s) ∧
    P (T/κ) ≤ -(η^2*D/κ)/2 ∧
    ∃ ρ ∈ Ioo 0 (T/κ/4), (∀ s ∈ Icc (T/κ-ρ) (T/κ+ρ), P s ≤ -(η^2*D/κ)/4) ∧
      (η^2*D/κ)*ρ/2 ≤ N (T/κ+ρ) - N (T/κ-ρ) := by
  have he : P (T/κ) ≤ -(η^2*D/κ)/2 := by
    rw [hconvert]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ η^2/κ)).trans_eq (by ring)
  refine ⟨?_,he,credit (by positivity) (by positivity) hP he hN⟩
  have hl : ∀ᶠ s in 𝓝[>] (0:ℝ), s < T/κ/4 :=
    (gt_mem_nhds (by positivity : 0 < T/κ/4) : ∀ᶠ s in 𝓝 (0:ℝ), s < T/κ/4).filter_mono
      nhdsWithin_le_nhds
  exact hl.and ((launch 1 hp h₁).and ((launch 4 hr h₂).and (launch 3 hq h₃)))

end TriOctagon.NativeCredit
