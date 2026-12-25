module

public import TriOctagon.NewtonFields

/-! # Compact windows and transfer of derivatives to real plane waves. -/

@[expose] public section
noncomputable section
namespace TriOctagon.WindowMode
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields NewtonProof Real Set
open scoped ContDiff

def wave (k : V) (θ : ℝ) (x : V) := Real.cos (dot x k + θ)
def test (k : V) (θ R : ℝ) (w : Scalar) (x : V) := w (R⁻¹ • x) * wave k θ x
def W (k : V) (θ R : ℝ) (w f : Scalar) := ∫ x, f x * test k θ R w x
def mode (k : V) (θ : ℝ) (f : Scalar) := ∫ x, f x * wave k θ x

variable {f w : Scalar} {R : ℝ}

theorem wave_smooth (k : V) (θ : ℝ) : ContDiff ℝ ∞ (wave k θ) := by
  unfold wave dot
  fun_prop

theorem wave_d (k : V) (θ : ℝ) (i : Fin 3) (x : V) :
    d i (wave k θ) x = k i * wave k (θ+π/2) x := by
  have hd : HasDerivAt (fun t : ℝ => x+t • axis i) (axis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have h := (((NewtonKernel.d_dot k hd).add_const θ).cos)
  have e := (DecayLaw.along (wave_smooth k θ) x i 0).unique h
  have hk : dot (axis i) k = k i := by fin_cases i <;> simp [axis,dot]
  simpa [hk,wave,← add_assoc,Real.cos_add_pi_div_two,mul_comm] using e

theorem test_cloud (hw : cloud w) (hR : 0 < R) (k : V) (θ : ℝ) : cloud (test k θ R w) := by
  have h : HasCompactSupport (fun x : V => w (R⁻¹ • x)) :=
    hw.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hR.ne'))
  exact ⟨(hw.1.comp (show ContDiff ℝ ∞ (fun x : V => R⁻¹ • x) by fun_prop)).mul (wave_smooth k θ),
    HasCompactSupport.mul_right h⟩

theorem test_d (hw : cloud w) (k : V) (θ R : ℝ) (i : Fin 3) (x : V) :
    d i (test k θ R w) x =
      R⁻¹ * test k θ R (d i w) x + k i * test k (θ+π/2) R w x := by
  let p (t : ℝ) := x+t • axis i
  have hd : HasDerivAt p (axis i) 0 := by
    simpa [p] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add x
  have hs : ContDiff ℝ ∞ (test k θ R w) :=
    (hw.1.comp (show ContDiff ℝ ∞ (fun x : V => R⁻¹ • x) by fun_prop)).mul (wave_smooth k θ)
  have h := (hw.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (hd.const_smul (R⁻¹))
  have e := (DecayLaw.along hs x i 0).unique (h.mul (DecayLaw.along (wave_smooth k θ) x i 0))
  simp only [zero_smul,add_zero,p,wave_d,Pi.smul_apply,map_smul,smul_eq_mul,Function.comp_apply] at e
  rw [e]
  unfold d test
  ring

theorem product {g : Scalar} (hf : Continuous f) (hg : cloud g) :
    Integrable (fun x => f x * g x) :=
  (hf.mul hg.1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hg.2)

theorem W_d (hf : ContDiff ℝ ∞ f) (hw : cloud w) (hR : 0 < R) (k : V) (θ : ℝ)
    (i : Fin 3) : W k θ R w (d i f) =
      -(R⁻¹ * W k θ R (d i w) f + k i * W k (θ+π/2) R w f) := by
  have ht := test_cloud hw hR k θ
  have h : Test f (test k θ R w) i :=
    ⟨hf.differentiable (by simp),ht.1.differentiable (by simp),
      product (d_smooth hf i).continuous ht, product hf.continuous (d_cloud ht i),
      support_vanishes (HasCompactSupport.mul_left ht.2) i⟩
  have e := parts h
  have hp : (fun x => f x * d i (test k θ R w) x) = fun x =>
      R⁻¹ * (f x * test k θ R (d i w) x) + k i * (f x * test k (θ+π/2) R w x) := by
    funext x
    rw [test_d hw]
    ring
  rw [hp,integral_add ((product hf.continuous (test_cloud (d_cloud hw i) hR k θ)).const_mul _)
    ((product hf.continuous (test_cloud hw hR k (θ+π/2))).const_mul _),
    integral_const_mul,integral_const_mul] at e
  unfold W
  rw [e,neg_neg]

theorem W_shift (k : V) (θ R : ℝ) (w f : Scalar) :
    W k (θ+π/2+π/2) R w f = - W k θ R w f := by
  simp only [W,test,wave,show θ+π/2+π/2=θ+π by ring,← add_assoc,cos_add_pi,mul_neg,integral_neg]

theorem W_dd (hf : ContDiff ℝ ∞ f) (hw : cloud w) (hR : 0 < R) (k : V) (θ : ℝ)
    (i : Fin 3) : W k θ R w (d i (d i f)) =
      R⁻¹^2 * W k θ R (d i (d i w)) f +
      2*k i*R⁻¹ * W k (θ+π/2) R (d i w) f - (k i)^2 * W k θ R w f := by
  rw [W_d (d_smooth hf i) hw hR,W_d hf (d_cloud hw i) hR,W_d hf hw hR,W_shift]
  ring

theorem W_lap (hf : ContDiff ℝ ∞ f) (hw : cloud w) (hR : 0 < R) (k : V) (θ : ℝ) :
    W k θ R w (lap f) = W k θ R w (d 0 (d 0 f)) + W k θ R w (d 1 (d 1 f))
      + W k θ R w (d 2 (d 2 f)) := by
  have h (i : Fin 3) := product (d_smooth (d_smooth hf i) i).continuous (test_cloud hw hR k θ)
  simp only [W,lap,add_mul]
  rw [← integral_add (h 0) (h 1)]
  exact integral_add ((h 0).add (h 1)) (h 2)

theorem W_compact (hf : cloud f) (hw : cloud w) (k : V) (θ : ℝ) :
    Tendsto (fun R => W k θ R w f) atTop (𝓝 (w 0 * mode k θ f)) := by
  obtain ⟨C,hC⟩ := hw.2.exists_bound_of_continuous hw.1.continuous
  rw [mode,← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * C)
    ?_ ?_ ((hf.1.continuous.integrable_of_hasCompactSupport hf.2).norm.mul_const C) ?_
  · filter_upwards [eventually_gt_atTop 0] with R hR
    exact (product hf.1.continuous (test_cloud hw hR k θ)).aestronglyMeasurable
  · filter_upwards with R
    filter_upwards with x
    simp only [test,wave,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact abs_cos_le_one _)).trans (hC _)
  · filter_upwards with x
    have h := hw.1.continuous.continuousAt.tendsto.comp
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).smul_const x)
    simp only [zero_smul,Function.comp_def] at h
    simpa only [test,mul_left_comm] using (h.mul_const (wave k θ x)).const_mul (f x)

end TriOctagon.WindowMode
