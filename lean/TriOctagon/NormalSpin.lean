module

public import TriOctagon.NormalSecants
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! A continuous extension of the native harmonic kick divided by the path parameter.
All identities with Native.step are restricted to regular prestages. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NormalForms
open Native Matrix Filter Topology

variable (p : Profile)

def crosses (t : ℝ) (w : Tri) (i j : Site) :=
  ((point p t w i).re * (w j).im - (point p t w j).re * (w i).im) /
    (‖point p t w i‖ * ‖point p t w j‖)

def harmonic (t : ℝ) (w : Tri) (i j : Site) :=
  3*crosses p t w i j - 4*t^2*crosses p t w i j ^ 3

def speed (t : ℝ) (w : Tri) (i : Site) :=
  p.l * (harmonic p t w i (i-1) + harmonic p t w i (i+1))

def spin (t q : ℝ) : ℂ :=
  ((-t*q^2/2 * Real.sinc (t*q/2)^2 : ℝ) : ℂ) +
    ((q * Real.sinc (t*q):ℝ):ℂ)*Complex.I

def second (t : ℝ) (w : Tri) : Tri := fun i =>
  w i + point p t w i * spin t (speed p t w i)

def full (t : ℝ) (w : Tri) := second p t (first p t w)

theorem base_ne (i : Site) : base p i ≠ 0 := by
  unfold base
  exact_mod_cast (p.pos i).ne'

theorem point_zero (w : Tri) : point p 0 w = base p := by simp [point]

theorem pair_secant (t : ℝ) (w : Tri) (i j : Site)
    (hi : point p t w i ≠ 0) (hj : point p t w j ≠ 0) :
    Native.pair (point p t w i) (point p t w j) = t * harmonic p t w i j := by
  have h : Real.sin ((point p t w j).arg - (point p t w i).arg) = t * crosses p t w i j := by
    rw [Real.sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hi,Complex.cos_arg hj,
      crosses,show (point p t w i).im = t * (w i).im by simp [point_apply],
      show (point p t w j).im = t * (w j).im by simp [point_apply]]
    have hni := norm_ne_zero_iff.mpr hi
    have hnj := norm_ne_zero_iff.mpr hj
    field_simp
  rw [Native.pair,Real.sin_three_mul,h,harmonic]
  ring

theorem kick_secant (t : ℝ) (w : Tri) (h : ∀ i, point p t w i ≠ 0) (i : Site) :
    Native.kick p.l (point p t w) i = t * speed p t w i := by
  rw [Native.kick,pair_secant p t w _ _ (h _) (h _),pair_secant p t w _ _ (h _) (h _),speed]
  ring

theorem sine (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Real.sinc_of_ne_zero hx,mul_div_cancel₀ _ hx]

theorem spin_exp (t q : ℝ) :
    Complex.exp (((t*q:ℝ):ℂ)*Complex.I) = 1 + (t:ℂ) * spin t q := by
  have hc : Real.cos (t*q) = 1 - 2 * Real.sin (t*q/2)^2 := by
    have hh := Real.cos_two_mul (t*q/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    linarith [Real.sin_sq_add_cos_sq (t*q/2)]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re,hc,sine]
    simp only [spin,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · rw [Complex.exp_ofReal_mul_I_im,sine]
    simp only [spin,Complex.add_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring

theorem second_secant (t : ℝ) (w : Tri) (h : ∀ i, point p t w i ≠ 0) :
    Native.sync p.l (point p t w) = point p t (second p t w) := by
  funext i
  rw [Native.sync,Native.turn,kick_secant p t w h,spin_exp]
  simp only [point_apply,second]
  ring

theorem full_secant (t : ℝ) (w : Tri) (h : ∀ i, stage p (point p t w) i ≠ 0) :
    update p (point p t w) = point p t (full p t w) := by
  change Native.sync p.l (stage p (point p t w)) = _
  rw [pre_secant] at h ⊢
  exact second_secant p _ _ h

theorem continuous_crosses (w : Tri) (i j : Site) :
    ContinuousAt (fun y : ℝ × Tri => crosses p y.1 y.2 i j) (0,w) := by
  have hc (a : Site) := (continuous_apply a).comp (continuous_point p)
  apply ContinuousAt.div
  · exact (((Complex.continuous_re.comp (hc i)).continuousAt.mul
      (Complex.continuous_im.comp ((continuous_apply j).comp continuous_snd)).continuousAt).sub
        ((Complex.continuous_re.comp (hc j)).continuousAt.mul
          (Complex.continuous_im.comp ((continuous_apply i).comp continuous_snd)).continuousAt))
  · exact (hc i).norm.continuousAt.mul (hc j).norm.continuousAt
  · exact mul_ne_zero (norm_ne_zero_iff.mpr (by rw [point_zero]; exact base_ne p _))
      (norm_ne_zero_iff.mpr (by rw [point_zero]; exact base_ne p _))

theorem continuous_second (w : Tri) :
    ContinuousAt (fun y : ℝ × Tri => second p y.1 y.2) (0,w) := by
  have hh (i j : Site) : ContinuousAt (fun y : ℝ × Tri => harmonic p y.1 y.2 i j) (0,w) := by
    have hc := continuous_crosses p w i j
    exact (continuousAt_const.mul hc).sub
      ((continuousAt_const.mul (continuous_fst.continuousAt.pow 2)).mul (hc.pow 3))
  rw [continuousAt_pi]
  intro i
  have hs : ContinuousAt (fun y : ℝ × Tri => speed p y.1 y.2 i) (0,w) :=
    continuousAt_const.mul ((hh i (i-1)).add (hh i (i+1)))
  have hspin : Continuous (fun y : ℝ × ℝ => spin y.1 y.2) := by unfold spin; fun_prop
  exact ((continuous_apply i).comp continuous_snd).continuousAt.add
    (((continuous_apply i).comp (continuous_point p)).continuousAt.mul
      (hspin.continuousAt.comp (continuous_fst.continuousAt.prodMk hs)))

theorem continuous_full (w : Tri) :
    ContinuousAt (fun y : ℝ × Tri => full p y.1 y.2) (0,w) :=
  (continuous_second p (first p 0 w)).comp
    (f := fun y : ℝ × Tri => (y.1, first p y.1 y.2)) (x := (0,w))
    (continuous_fst.continuousAt.prodMk (continuous_first p).continuousAt)

theorem crosses_zero (w : Tri) (i j : Site) :
    crosses p 0 w i j = (w j).im / p.r j - (w i).im / p.r i := by
  have hi := p.pos i
  have hj := p.pos j
  simp only [crosses,point_zero,base,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hi,abs_of_pos hj]
  field_simp

def common (b : Vec) := 3*p.l*∑ j, b j/p.r j

theorem speed_zero (w : Tri) (i : Site) :
    speed p 0 w i = common p (im w) - 9*p.l*((w i).im/p.r i) := by
  have hu : (Finset.univ : Finset Site) = {i,i-1,i+1} := by revert i; decide
  have h₁ : i ∉ ({i-1,i+1} : Finset Site) := by revert i; decide
  have h₂ : i-1 ∉ ({i+1} : Finset Site) := by revert i; decide
  simp only [speed,harmonic,crosses_zero,common,im,hu,Finset.sum_insert h₁,
    Finset.sum_insert h₂,Finset.sum_singleton]
  ring

theorem real_full (w : Tri) : re (full p 0 w) = block p 1 *ᵥ re w := by
  funext i
  simp [re,full,second,first_zero,point_zero,base,spin]

theorem imag_full (w : Tri) :
    im (full p 0 w) = d p • (block p 0 *ᵥ im w) +
      common p (block p 0 *ᵥ im w) • p.r := by
  have hi : im (first p 0 w) = block p 0 *ᵥ im w := by funext i; simp [im,first_zero]
  funext i
  change (second p 0 (first p 0 w) i).im = _
  rw [second,speed_zero,hi,first_zero,point_zero]
  simp [base,spin,d]
  have hn := (p.pos i).ne'
  field_simp
  ring

end TriOctagon.NormalForms
