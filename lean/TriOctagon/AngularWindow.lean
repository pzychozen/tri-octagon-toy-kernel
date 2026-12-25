module

public import TriOctagon.PairedSignals
public import TriOctagon.Hamiltonian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Delayed scalar and directional moments in the reduced exterior map.
Rotate by a common phase and a linear factor at the midpoint of the path range. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PairedSignals
open scoped Real
open Complex MeasureTheory

def kernel (k x : ℝ) := phase (-x)*(1+I*k*x)
def orient (k y : ℝ) := phase y*(1-I*k*y)

theorem positive_kernel {x y k : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hk : 0 ≤ k) (hw : |y-x| < π/2) :
    0 < (orient k y * kernel k x).re := by
  have a := abs_lt.mp hw
  have hc := Real.cos_pos_of_mem_Ioo a
  have hs : 0 ≤ (y-x)*Real.sin (y-x) := by
    rcases le_total 0 (y-x) with ha|ha
    · exact mul_nonneg ha (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [a.2,Real.pi_pos]))
    · exact mul_nonneg_of_nonpos_of_nonpos ha
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le ha (by linarith [a.1,Real.pi_pos]))
  have e : orient k y * kernel k x =
      phase (y-x)*((1-I*k*y)*(1+I*k*x)) := by
    rw [orient,kernel,sub_eq_add_neg y x,phase_add]
    ring
  rw [e,show (phase (y-x)*((1-I*k*y)*(1+I*k*x))).re =
    Real.cos (y-x)*(1+k^2*x*y)+k*((y-x)*Real.sin (y-x)) by
      simp only [phase,Complex.exp_mul_I,mul_re,mul_im,add_re,add_im,sub_re,sub_im,
        one_re,one_im,I_re,I_im,ofReal_re,ofReal_im,cos_ofReal_re,sin_ofReal_re,
        cos_ofReal_im,sin_ofReal_im];ring]
  exact add_pos_of_pos_of_nonneg (mul_pos hc (by positivity)) (mul_nonneg hk hs)

theorem nonzero {w x : ℝ → ℝ} {k y : ℝ}
    (hc : Continuous w) (hx : Continuous x) (hn : ∀ t, 0 ≤ x t)
    (hy : 0 ≤ y) (hk : 0 ≤ k) (hr : ∀ t, |y-x t| < π/2)
    (hp : ∀ t, 0 ≤ w t) (he : ∃ t ∈ Set.Icc 0 (2*π), 0 < w t) :
    (∫ t in (0:ℝ)..2*π, (w t:ℂ)*kernel k (x t)) ≠ 0 := by
  let f (t : ℝ) := orient k y*((w t:ℂ)*kernel k (x t))
  have hf : Continuous f := by unfold f kernel phase; fun_prop
  have e (t : ℝ) : (f t).re = w t*(orient k y * kernel k (x t)).re := by
    rw [show f t = ↑(w t)*(orient k y*kernel k (x t)) by unfold f;ring,mul_re,ofReal_re,ofReal_im];ring
  obtain ⟨u,hu,hp'⟩ := he
  have h : 0 < ∫ t in (0:ℝ)..2*π, (f t).re := by
    apply intervalIntegral.integral_pos (by positivity) (Complex.continuous_re.comp hf).continuousOn
    · exact fun t _ => by rw [Function.comp_apply,e]; exact mul_nonneg (hp t) (positive_kernel (hn t) hy hk (hr t)).le
    · exact ⟨u,hu,by rw [Function.comp_apply,e];exact mul_pos hp' (positive_kernel (hn u) hy hk (hr u))⟩
  intro hz
  have hi : (∫ t in (0:ℝ)..2*π, f t) = 0 := by
    unfold f
    rw [intervalIntegral.integral_const_mul,hz,mul_zero]
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (0:ℝ) (2*π) (μ := volume))
  rw [hi,map_zero] at hre
  exact h.ne' hre

theorem sector {β D R : ℝ} {d : ℝ → ℝ} (hd : Continuous d) (hp : ∀ t, 0 < d t)
    (hb : 0 ≤ β) (hm : 0 ≤ D) (hw : ∀ t, |D-d t| ≤ R) (hν : β*R < π/2)
    {k : ℝ} (hk : 0 ≤ k) {f : ℝ → ℝ} (hf : Continuous f)
    (hf' : ∃ t ∈ Set.Icc 0 (2*π), f t ≠ 0) (n : ℕ) :
    (∫ t in (0:ℝ)..2*π, ↑((f t)^2/(d t)^n)*kernel k (β*d t)) ≠ 0 := by
  apply nonzero (y := β*D) (by fun_prop (disch := exact fun t => pow_ne_zero _ (hp t).ne'))
    (by fun_prop) (fun t => mul_nonneg hb (hp t).le) (mul_nonneg hb hm) hk
  · intro t
    rw [← mul_sub,abs_mul,abs_of_nonneg hb]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hw t) hb) hν
  · exact fun t => div_nonneg (sq_nonneg _) (pow_nonneg (hp t).le n)
  · obtain ⟨t,ht,hn⟩ := hf'
    exact ⟨t,ht,div_pos (sq_pos_of_ne_zero hn) (pow_pos (hp t) n)⟩

theorem moments {β D R : ℝ} {d : ℝ → ℝ} (hd : Continuous d) (hp : ∀ t, 0 < d t)
    (hb : 0 ≤ β) (hm : 0 ≤ D) (hw : ∀ t, |D-d t| ≤ R) (hν : β*R < π/2) :
    (∫ t in (0:ℝ)..2*π, ↑(Real.sin t^2/d t)*kernel 0 (β*d t)) ≠ 0 ∧
    (∫ t in (0:ℝ)..2*π, ↑(Real.cos t^2/d t)*kernel 0 (β*d t)) ≠ 0 ∧
    (∫ t in (0:ℝ)..2*π, ↑(Real.sin t^2/d t^3)*kernel 1 (β*d t)) ≠ 0 := by
  have hs : ∃ t ∈ Set.Icc 0 (2*π), Real.sin t ≠ 0 :=
    ⟨π/2,⟨by positivity,by linarith [Real.pi_pos]⟩,by simp⟩
  have hc : ∃ t ∈ Set.Icc 0 (2*π), Real.cos t ≠ 0 :=
    ⟨0,⟨le_rfl,by positivity⟩,by simp⟩
  exact ⟨by simpa using sector hd hp hb hm hw hν (le_refl 0) Real.continuous_sin hs 1,
    by simpa using sector hd hp hb hm hw hν (le_refl 0) Real.continuous_cos hc 1,
    sector hd hp hb hm hw hν zero_le_one Real.continuous_sin hs 3⟩

def delayed (β : ℝ) (d : ℝ → ℝ) (t : ℝ) :=
  (Real.sin t:ℂ)*phase (-(β*d t))/d t
def row (β : ℝ) (d : ℝ → ℝ) (t : ℝ) :=
  (Real.cos t:ℂ)*phase (-(β*d t))/d t
def reduced (β : ℝ) (d : ℝ → ℝ) (t : ℝ) :=
  (↑(Real.sin t^2/d t^3):ℂ)*kernel 1 (β*d t)

theorem path_derivative (β c : ℝ) {d : ℝ → ℝ} (t : ℝ) (hp : 0 < d t)
    (hd : HasDerivAt d (c*Real.sin t/d t) t) :
    HasDerivAt (delayed β d) (row β d t - c * reduced β d t) t := by
  have hn : (d t:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have w := (((hd.const_mul β).neg.ofReal_comp.mul_const I).cexp)
  convert (((Real.hasDerivAt_sin t).ofReal_comp.mul w).div hd.ofReal_comp hn) using 1
  · rfl
  unfold row reduced kernel phase
  simp only [Pi.neg_apply,Pi.mul_apply]
  push_cast
  field_simp
  ring

theorem scalar_nonzero {β D R c : ℝ} {d : ℝ → ℝ} (hp : ∀ t, 0 < d t)
    (hd : ∀ t, HasDerivAt d (c*Real.sin t/d t) t) (hc : 0 < c)
    (hb : 0 ≤ β) (hm : 0 ≤ D) (hw : ∀ t, |D-d t| ≤ R) (hν : β*R < π/2) :
    (∫ t in (0:ℝ)..2*π, row β d t) ≠ 0 := by
  have h : Continuous d := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi : Continuous (row β d) := by
    unfold row phase
    fun_prop (disch := exact fun t => ofReal_ne_zero.mpr (hp t).ne')
  have hj : Continuous (reduced β d) := by
    unfold reduced kernel phase
    fun_prop (disch := exact fun t => pow_ne_zero _ (hp t).ne')
  have hi' := hi.intervalIntegrable 0 (2*π) (μ := volume)
  have hj' := (hj.const_mul (c:ℂ)).intervalIntegrable 0 (2*π) (μ := volume)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => path_derivative β c t (hp t) (hd t)) (hi'.sub hj')
  rw [intervalIntegral.integral_sub hi' hj',intervalIntegral.integral_const_mul] at he
  simp only [delayed,Real.sin_two_pi,Real.sin_zero,ofReal_zero,zero_mul,zero_div,
    sub_zero,sub_eq_zero] at he
  rw [he]
  exact mul_ne_zero (ofReal_ne_zero.mpr hc.ne') (moments h hp hb hm hw hν).2.2

end TriOctagon.PairedSignals
