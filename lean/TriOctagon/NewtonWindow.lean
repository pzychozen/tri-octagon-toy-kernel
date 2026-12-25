module

public import TriOctagon.NewtonWave

/-! # Pointwise nonzero-frequency limit using compact windows.

Moving the Laplacian onto successively differentiated windows suppresses
boundary terms. No absolute integrability of the field is presumed. -/

@[expose] public section
noncomputable section
namespace TriOctagon.WindowMode
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields NewtonProof Real Set
open scoped ContDiff

variable {f w : Scalar} {k : V}

def Shrinks (f : Scalar) (k : V) (n : ℕ) :=
  ∀ (θ : ℝ) (w : Scalar), cloud w →
    Tendsto (fun R => R⁻¹^n * W k θ R w f) atTop (𝓝 0)

theorem uniform_bound (hf : Continuous f) (hd : Tendsto f (cocompact V) (𝓝 0)) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (hd.norm.eventually (gt_mem_nhds (by simp : ‖(0:ℝ)‖ < 1)))
  obtain ⟨C,hC⟩ := hK.bddAbove_image hf.norm.continuousOn
  refine ⟨max 1 C,fun x => ?_⟩
  by_cases hx : x ∈ K
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right _ _)
  · exact (le_of_lt (show ‖f x‖ < 1 from h hx)).trans (le_max_left _ _)

theorem start (hf : Continuous f) (hd : Tendsto f (cocompact V) (𝓝 0)) (k : V) :
    Shrinks f k 4 := by
  obtain ⟨C,hC⟩ := uniform_bound hf hd
  intro θ w hw
  have hi : Integrable (fun x => C * ‖w x‖) := (hw.1.continuous.integrable_of_hasCompactSupport hw.2).norm.const_mul C
  refine squeeze_zero_norm' ?_ ((show Tendsto (fun R : ℝ => R) atTop atTop from tendsto_id).const_div_atTop (∫ x, C * ‖w x‖))
  filter_upwards [eventually_gt_atTop 0] with R hR
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => f x * test k θ R w x) R (hR:=hR.le)
  rw [show Module.finrank ℝ V = 3 by simp [V],smul_eq_mul] at he
  have hu : ‖(R^3)⁻¹ * W k θ R w f‖ ≤ ∫ x, C * ‖w x‖ := by
    unfold W
    rw [← he]
    apply norm_integral_le_of_norm_le hi
    filter_upwards with x
    simp only [test,wave,inv_smul_smul₀ hR.ne',norm_mul]
    exact mul_le_mul (hC _) (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)) (by positivity)
      ((norm_nonneg (f x)).trans (hC x))
  rw [show R⁻¹^4 * W k θ R w f = ((R^3)⁻¹ * W k θ R w f) / R by ring,
    norm_div,Real.norm_eq_abs R,abs_of_pos hR]
  exact div_le_div_of_nonneg_right hu hR.le

theorem step (hf : ContDiff ℝ ∞ f) (hl : cloud (lap f)) (hk : 0 < dot k k)
    {n : ℕ} (hs : Shrinks f k (n+1)) (θ : ℝ) (hw : cloud w) :
    Tendsto (fun R => R⁻¹^n * W k θ R w f) atTop
      (𝓝 (-(0^n * (w 0 * mode k θ (lap f))) / dot k k)) := by
  let E (i : Fin 3) (R : ℝ) :=
    R⁻¹ * (R⁻¹^(n+1) * W k θ R (d i (d i w)) f) +
    2*k i * (R⁻¹^(n+1) * W k (θ+π/2) R (d i w) f)
  have he (i : Fin 3) : Tendsto (E i) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_add] using!
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).mul (hs θ _ (d_cloud (d_cloud hw i) i))).add
        ((hs (θ+π/2) _ (d_cloud hw i)).const_mul (2*k i))
  have hh := ((he 0).add (he 1)).add (he 2)
  have hm := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow n).mul (W_compact hl hw k θ)
  have ht := (hh.sub hm).div_const (dot k k)
  simp only [zero_add,zero_sub] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [div_eq_iff hk.ne',W_lap hf hw hR]
  simp only [W_dd hf hw hR,E,dot,pow_succ]
  ring

theorem down (hf : ContDiff ℝ ∞ f) (hl : cloud (lap f)) (hk : 0 < dot k k)
    {n : ℕ} (hs : Shrinks f k (n+1+1)) : Shrinks f k (n+1) := by
  intro θ w hw
  simpa using step hf hl hk hs θ hw

theorem converge (hf : ContDiff ℝ ∞ f) (hd : Tendsto f (cocompact V) (𝓝 0))
    (hl : cloud (lap f)) (hk : 0 < dot k k) (θ : ℝ) (hw : cloud w) (h0 : w 0 = 1) :
    Tendsto (fun R => W k θ R w f) atTop (𝓝 (-mode k θ (lap f) / dot k k)) := by
  have hs : Shrinks f k 1 := down hf hl hk (down hf hl hk (down hf hl hk (start hf.continuous hd k)))
  simpa [h0] using step hf hl hk (n:=0) hs θ hw

end TriOctagon.WindowMode
