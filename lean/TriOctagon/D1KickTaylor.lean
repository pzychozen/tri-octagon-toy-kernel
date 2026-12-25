module

public import TriOctagon.D1Taylor

/-! The doubled angle identity determines the quadratic and cubic
coefficients of the desingularized exponential, including at h = 0. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Filter Topology

theorem J.matching {f g : ℝ → ℝ} {a b c d e k l m : ℝ}
    (hf : J f a b c d) (hg : J g e k l m) (he : ∀ t, f t = g t) :
    a = e ∧ b = k ∧ c = l ∧ d = m := hf.coeff hg (Eventually.of_forall he)

theorem twice (h t : ℝ) : E h (2*t) = 2*E h t - h*(E h t * E h t) := by
  by_cases hz : h = 0
  · simp [hz]; ring
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz)
  have he : E h t * h = 1 - ResponseDrift.factor (-(h*t)) := by rw [mul_comm,E_mul]
  rw [E_mul,show -(h*(2*t)) = -(h*t)+-(h*t) by ring,← factor_plus]
  linear_combination (2-(h:ℂ)*E h t - (1-ResponseDrift.factor (-(h*t)))) * -he

theorem exponential (h : ℝ) :
    J (fun t => (E h t).re) 0 0 (h/2) 0 ∧
    J (fun t => (E h t).im) 0 1 0 (-(h^2)/6) := by
  let F (t : ℝ) := dslope remExp 0 (h*t)
  have hc : ContDiffAt ℝ ⊤ F 0 := by
    exact ((((remExp_diff.contDiffAt (x := h*0)).analyticAt.dslope 0).contDiffAt).comp 0
      (f := fun t => h*t) (by fun_prop))
  have he : F 0 = Complex.I := by simp [F,dslope_same,remExp_deriv.deriv]
  obtain ⟨a,b,_,hr⟩ := J.expand (re_contDiff.contDiffAt.comp 0 (f := F) hc).analyticAt
  obtain ⟨c,d,_,hi⟩ := J.expand (im_contDiff.contDiffAt.comp 0 (f := F) hc).analyticAt
  have hu : J (fun t => (E h t).re) 0 0 a b := by
    simpa [Function.comp_def,E,show (dslope remExp 0 (h*0)) = Complex.I from he,
      F,dslope_same,remExp_deriv.deriv] using J.var.mul hr
  have hv : J (fun t => (E h t).im) 0 1 c d := by
    simpa [Function.comp_def,E,F,dslope_same,remExp_deriv.deriv] using J.var.mul hi
  have hp := (hu.pre 2).matching ((hu.scale 2).sub (((hu.mul hu).sub (hv.mul hv)).scale h))
    (fun t => by rw [twice]; simp [Complex.mul_re,Complex.mul_im])
  have hq := (hv.pre 2).matching ((hv.scale 2).sub (((hu.mul hv).add (hv.mul hu)).scale h))
    (fun t => by rw [twice]; simp [Complex.mul_re,Complex.mul_im])
  have ha : a = h/2 := by linarith only [hp.2.2.1]
  have hb : c = 0 := by linarith only [hq.2.2.1]
  rw [ha,hb] at hp hq
  exact ⟨hu.change rfl rfl ha (by linarith only [hp.2.2.2]),
    hv.change rfl rfl hb (by linarith only [hq.2.2.2])⟩

end TriOctagon.D1
