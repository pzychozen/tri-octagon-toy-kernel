module

public import TriOctagon.NewtonWindow
public import TriOctagon.NewtonModes
public import TriOctagon.TransverseMode

/-! # Deriving the transverse projector from the actual all-space field.
Angular wavevectors are used, with the negative exponential convention. -/

@[expose] public section
noncomputable section
namespace TriOctagon.WindowMode
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields NewtonProof Real Set
open scoped ContDiff

variable {f w : Scalar} {M H : Vector} {μ : ℝ} {k : V}

def fourier (k : V) (f : Scalar) : ℂ :=
  ∫ x, (f x : ℂ) * Complex.exp (-(dot x k : ℂ) * Complex.I)

def spectrum (k : V) (M : Vector) : TransverseMode.Mode :=
  fun i => fourier k (comp M i)

def windowed (k : V) (w : Scalar) (H : Vector) (R : ℝ) : TransverseMode.Mode :=
  fun i => fourier k (fun x => comp H i x * w (R⁻¹ • x))

theorem quadrature (k : V) (hf : cloud f) :
    fourier k f = (mode k 0 f : ℂ) + (mode k (π/2) f : ℂ)*Complex.I := by
  have h (θ : ℝ) := compact_mul hf (wave_smooth k θ).continuous
  unfold fourier mode
  rw [← integral_complex_ofReal,← integral_complex_ofReal,← integral_mul_const,
    ← integral_add (h 0).ofReal ((h (π/2)).ofReal.mul_const _)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,Real.cos_add_pi_div_two,add_zero,Complex.ofReal_mul,Complex.ofReal_cos,
    Complex.ofReal_neg,Complex.ofReal_sin,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem window_quadrature {R : ℝ} (hR : 0 < R) (hw : cloud w)
    (hf : ContDiff ℝ ∞ f) (k : V) :
    fourier k (fun x => f x * w (R⁻¹ • x)) =
      (W k 0 R w f : ℂ) + (W k (π/2) R w f : ℂ)*Complex.I := by
  have hc : HasCompactSupport (fun x : V => w (R⁻¹ • x)) :=
    hw.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hR.ne'))
  have ht : cloud (fun x => f x * w (R⁻¹ • x)) :=
    ⟨hf.mul (hw.1.comp (show ContDiff ℝ ∞ (fun x : V => R⁻¹ • x) by fun_prop)),
      HasCompactSupport.mul_left hc⟩
  rw [quadrature k ht]
  simp only [mode,W,test,mul_assoc]

theorem plane_limit (h : Magnetic μ M H) (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (hk : 0 < dot k k) (hw : cloud w) (h0 : w 0 = 1) (i : Fin 3) (θ : ℝ) :
    Tendsto (fun R => (W k θ R w (comp H i) : ℂ)) atTop
      (𝓝 ((μ : ℂ) * ((coeff M k θ i : ℂ) -
        (k i : ℂ) * (dot k (coeff M k θ) : ℂ) / (dot k k : ℂ)))) := by
  have hl : cloud (lap (comp H i)) := by
    rw [lap_field h hm hμ i]
    have hp := curl_cloud (curl_cloud hm) i
    exact ⟨contDiff_const.mul hp.1,HasCompactSupport.mul_left hp.2⟩
  have ht := converge (h.regular i) (h.vanishes i) hl hk θ hw h0
  rw [mode_field h hm hμ] at ht
  have he : -(-μ * (dot k k * coeff M k θ i - k i * dot k (coeff M k θ))) / dot k k =
      μ * (coeff M k θ i - k i * dot k (coeff M k θ) / dot k k) := by
    field_simp
  rw [he] at ht
  simpa only [Function.comp_def,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub]
    using (Complex.continuous_ofReal.tendsto _).comp ht

theorem transverse (h : Magnetic μ M H) (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (hk : 0 < dot k k) (hw : cloud w) (h0 : w 0 = 1) :
    Tendsto (windowed k w H) atTop
      (𝓝 ((μ : ℂ) • TransverseMode.projection k (spectrum k M))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hl := plane_limit h hm hμ hk hw h0 i
  have ht := (hl 0).add ((hl (π/2)).mul_const Complex.I)
  have hs (i : Fin 3) : spectrum k M i =
      (coeff M k 0 i : ℂ) + (coeff M k (π/2) i : ℂ) * Complex.I := quadrature k (hm i)
  convert! ht.congr' (show ∀ᶠ R in atTop,
      (W k 0 R w (comp H i) : ℂ) + (W k (π/2) R w (comp H i) : ℂ)*Complex.I =
      windowed k w H R i by
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact (window_quadrature hR hw (h.regular i) k).symm) using 2
  simp only [Pi.smul_apply,smul_eq_mul,TransverseMode.projection,TransverseMode.along,hs,
    dot,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem window_exists : ∃ w, cloud w ∧ w 0 = 1 := by
  let b := PosedSource.bump 1
  have h : 0 < b 0 := expNegInvGlue.pos_of_pos (by norm_num [dot] : 0 < (1:ℝ)^2-dot 0 0)
  have hc : HasCompactSupport b := RadialSource.support one_pos (fun x hx =>
    PosedSource.bump_outside 1 x (by rw [← RadialSource.radius_sq]; nlinarith))
  exact ⟨fun x => b x * (b 0)⁻¹,⟨(PosedSource.bump_smooth _).mul contDiff_const,
    HasCompactSupport.mul_right hc⟩,mul_inv_cancel₀ h.ne'⟩

/-- E7 for the E5 potential, independent of the choice of cutoff at infinity. -/
theorem potential (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (hk : 0 < dot k k) (hw : cloud w) (h0 : w 0 = 1) :
    Tendsto (windowed k w (B (μ/(4*π)) M)) atTop
      (𝓝 ((μ : ℂ) • TransverseMode.projection k (spectrum k M))) :=
  transverse ((magnetic_iff hm hμ).mpr rfl) hm hμ hk hw h0

/-- The limit has exactly the two nonzero-mode constraints. -/
theorem constraints (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0)
    (hk : 0 < dot k k) (hw : cloud w) (h0 : w 0 = 1) (P : TransverseMode.Mode) :
    Tendsto (windowed k w (B (μ/(4*π)) M)) atTop (𝓝 P) ↔
      (TransverseMode.along k P = 0 ∧
        TransverseMode.turn k ((fun i => P i / (μ : ℂ)) - spectrum k M) = 0) := by
  rw [TransverseMode.solution hk hμ]
  exact ⟨fun h => tendsto_nhds_unique h (potential hm hμ hk hw h0),
    fun he => he.symm ▸ potential hm hμ hk hw h0⟩

end TriOctagon.WindowMode
