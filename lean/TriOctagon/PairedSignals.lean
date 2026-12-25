module

public import TriOctagon.CarrierMean

/-! The pulse theorem works on each transformed mode at any cutoff. The
identification results start from the two-column exterior reduction. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PairedSignals
open Complex
open scoped ComplexConjugate

def phase (θ : ℝ) := exp (↑θ*I)
def history (f : ℝ → ℝ) (ω t : ℝ) := ∫ s in (0:ℝ)..t, (f s:ℂ)*phase (ω*s)
def mode (β τ c d : ℝ) (p m : ℂ) : ℂ :=
  β * phase τ * (phase (c-d)*conj p + phase (c+d)*conj m)
def bias (β τ c d : ℝ) (p m : ℂ) :=
  ‖mode β τ c d p m‖^2 - ‖mode β τ (-c) (-d) p m‖^2

theorem phase_add (c d : ℝ) : phase (c+d) = phase c * phase d := by
  simp [phase,add_mul,exp_add]

theorem phase_norm (c : ℝ) : ‖phase c‖ = 1 := norm_exp_ofReal_mul_I _

theorem phase_neg (c : ℝ) : phase (-c) = conj (phase c) := by
  simp [phase,← Complex.exp_conj]

theorem modulus (β τ c d : ℝ) (p m : ℂ) :
    ‖mode β τ c d p m‖^2 =
      β^2 * ‖phase (-d)*conj p + phase d*conj m‖^2 := by
  rw [mode,sub_eq_add_neg,phase_add,phase_add c d,mul_assoc (phase c),mul_assoc (phase c),← mul_add]
  simp only [norm_mul,phase_norm,mul_one,one_mul,mul_pow,norm_real,Real.norm_eq_abs,sq_abs]

theorem criterion (β τ c d : ℝ) (p m : ℂ) :
    bias β τ c d p m = -4*β^2*Real.sin (2*d)*(p*conj m).im := by
  rw [bias,modulus,modulus,neg_neg,phase_neg]
  simp only [phase,Complex.exp_mul_I,Complex.sq_norm,normSq_apply,add_re,add_im,mul_re,mul_im,
    conj_re,conj_im,I_re,I_im,cos_ofReal_re,sin_ofReal_re,
    cos_ofReal_im,sin_ofReal_im,Real.sin_two_mul]
  ring

theorem finite_pulses (β τ θ ω t : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    let p := history f ω t
    let m := history g ω t
    let s := (p+m)/2
    let a := (p-m)/2
    bias β τ (n*Real.pi) (n*θ) p m = 8*β^2*Real.sin (2*n*θ)*(s*conj a).im := by
  dsimp only
  rw [criterion,← mul_assoc 2 (n:ℝ)]
  simp only [mul_im, conj_im, conj_re, div_ofNat_re, div_ofNat_im, add_im, add_re, sub_im, sub_re]
  ring

theorem proportional (β τ c d k : ℝ) (p : ℂ) : bias β τ c d p (k*p) = 0 := by
  rw [criterion]
  simp only [mul_im,mul_re,conj_re,conj_im,ofReal_re,ofReal_im]
  ring

theorem real_histories (β τ c d k ω t : ℝ) (f : ℝ → ℝ) :
    bias β τ c d (history f ω t) (history (fun s => k*f s) ω t) = 0 := by
  have eq : history (fun s => k*f s) ω t = ↑k*history f ω t := by
    simp [history,mul_assoc,intervalIntegral.integral_const_mul]
  rw [eq,proportional]

theorem swap (β τ c d : ℝ) (p m : ℂ) :
    bias β τ c d m p = -bias β τ c d p m := by
  rw [criterion,criterion]
  simp [mul_im]
  ring

theorem common_time (β τ c d u : ℝ) (p m : ℂ) :
    bias β τ c d (phase u*p) (phase u*m) = bias β τ c d p m := by
  have h : phase u*conj (phase u) = 1 := by rw [mul_conj,← Complex.sq_norm,phase_norm]; norm_num
  rw [criterion,criterion,map_mul,show phase u*p*(conj (phase u)*conj m) =
    phase u*conj (phase u)*(p*conj m) by ring,h,one_mul]

/-- Sum and difference channels after absorbing fixed gains and moments.
The scalar row at height h is proportional to (ξ-ih, ξ+ih). -/
def scalar (H : ℂ) (ξ h : ℝ) (p m : ℂ) :=
  H*((ξ-h*I)*p+(ξ+h*I)*m)

theorem plane (H : ℂ) (ξ : ℝ) (p m : ℂ) :
    scalar H ξ 0 p m = H*ξ*(p+m) := by simp [scalar]; ring

theorem aliasing (H : ℂ) (ξ : ℝ) (a : ℂ) :
    scalar H ξ 0 a 0 = scalar H ξ 0 0 a ∧
    scalar H ξ 0 a 0 = scalar H ξ 0 (a*(1+I)/2) (a*(1-I)/2) := by
  simp only [plane]
  exact ⟨by ring,by ring⟩

theorem two_rows {H K p m q r : ℂ} {ξ h η k : ℝ} (hH : H ≠ 0) (hK : K ≠ 0)
    (hn : ξ*k-η*h ≠ 0)
    (u : scalar H ξ h p m = scalar H ξ h q r)
    (v : scalar K η k p m = scalar K η k q r) : p = q ∧ m = r := by
  unfold scalar at u v
  replace u := mul_left_cancel₀ hH u
  replace v := mul_left_cancel₀ hK v
  have d : 2*I*((ξ:ℂ)*k-η*h) ≠ 0 := by
    have hc : ((ξ:ℂ)*k-η*h) ≠ 0 := by exact_mod_cast hn
    exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hc
  constructor
  · apply mul_left_cancel₀ d
    linear_combination (η+k*I)*u - (ξ+h*I)*v
  · apply mul_left_cancel₀ d
    linear_combination (ξ-h*I)*v - (η-k*I)*u

theorem registered (K a : ℝ) (hk : K < 3) (ha : 0 < a) :
    (3-K)*(-a)-(3-K)*a ≠ 0 ∧ (3-K)*a-(-K)*a ≠ 0 := by
  have : 0 < (3-K)*a := by positivity
  constructor <;> nlinarith

theorem calibrated {A B u v p m q r : ℂ} (ha : A ≠ 0) (hb : B ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hs : A*(u*p+v*m) = A*(u*q+v*r)) (hd : B*(u*p-v*m) = B*(u*q-v*r)) :
    p = q ∧ m = r := by
  replace hs := mul_left_cancel₀ ha hs
  replace hd := mul_left_cancel₀ hb hd
  constructor
  · apply mul_left_cancel₀ hu
    linear_combination hs/2 + hd/2
  · apply mul_left_cancel₀ hv
    linear_combination hs/2 - hd/2

theorem power (H a : ℂ) (ξ h : ℝ) : ‖scalar H ξ h a 0‖ = ‖scalar H ξ h 0 a‖ := by
  have e : (ξ:ℂ)-h*I = conj ((ξ:ℂ)+h*I) := by simp [sub_eq_add_neg]
  simp only [scalar,e,mul_zero,add_zero,zero_add,norm_mul,norm_conj]

end TriOctagon.PairedSignals
