module

public import TriOctagon.DriftFactors

/-! RD §8 and D1. Conjugation preserves the ordered real coefficients.
The assigned diagnostic always comes from the aligned profile. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Native Symmetry
open scoped Real ComplexConjugate

def F (h : ℝ) (x : Vec) := Native.step h (h/6) (h/30) (1+x)
def radial (r : Vec) : Tri := fun i => (r i : ℂ)
def flip (z : Tri) : Tri := fun i => conj (z i)
def factor (ω : ℝ) := Complex.exp ((ω:ℂ)*Complex.I)
def relative (h : ℝ) (x : Vec) (z : Tri) (ω : ℝ) :=
  F h x z = rotate (factor ω) z

theorem zero_step (x : Vec) (z : Tri) : F 0 x z = z := by
  funext i
  simp [F,step,pre,sync,kick]

theorem radial_fixed {r x : Vec} (h : ℝ) (hh : 0 < h) (ha : aligned x r) :
    F h x (radial r) = radial r := by
  let p : NormalForms.Profile := {
    ε := h, g := h/6, l := h/30, r := r, k := 1+x
    pos := fun i => (ha i).1
    coupling := by positivity
    fixed := fun i => by
      simp only [Pi.add_apply,Pi.one_apply]
      unfold aligned sigma at ha
      linear_combination h * (ha i).2 }
  exact NormalForms.base_fixed p

theorem conjugate_step (h : ℝ) (x : Vec) (z : Tri) :
    F h x (flip z) = flip (F h x z) := by
  have hp : pre h (h/6) (1+x) (flip z) = flip (pre h (h/6) (1+x) z) := by
    funext i
    simp [pre,flip,lap,map_ofNat]
  have hk (v : Tri) (i : Site) : kick (h/30) (flip v) i = -kick (h/30) v i := by
    simp only [kick,flip,pair_conj]
    ring
  funext i
  unfold F step
  rw [hp,sync,hk]
  simp [sync,flip,Native.turn,← Complex.exp_conj]

theorem conjugate_rate {h ω : ℝ} {x : Vec} {z : Tri} (he : relative h x z ω) :
    relative h x (flip z) (-ω) := by
  unfold relative at *
  rw [conjugate_step,he]
  funext i
  simp [flip,rotate,factor,← Complex.exp_conj]

theorem small_angle {ω : ℝ} (hw : ω ≠ 0) (hb : |ω| < π) : (factor ω).im ≠ 0 := by
  rw [factor,Complex.exp_ofReal_mul_I_im]
  have he := abs_lt.mp hb
  rcases lt_or_gt_of_ne hw with hn|hp
  · have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hn) (by linarith : -ω < π)
    rw [Real.sin_neg] at hs
    linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi hp he.2).ne'

theorem distinct_states {h ω : ℝ} {x z₀r : Vec} {z : Tri} (hh : 0 < h)
    (ha : aligned x z₀r) (hz : z 0 ≠ 0) (he : relative h x z ω)
    (hw : ω ≠ 0) (hb : |ω| < π) :
    radial z₀r ≠ z ∧ radial z₀r ≠ flip z ∧ z ≠ flip z := by
  have him := small_angle hw hb
  have hn : (factor (-ω)).im = -(factor ω).im := by
    rw [factor,factor,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im,Real.sin_neg]
  have hc := conjugate_rate he
  have hs (a : ℝ) (u : Tri) (hnz : u 0 ≠ 0) (hu : relative h x u a)
      (hd : (factor a).im ≠ 0) : radial z₀r ≠ u := by
    intro ha'
    have hf := radial_fixed h hh ha
    rw [ha'] at hf
    have hm : (1:ℂ)*u 0 = factor a * u 0 := by
      rw [one_mul]
      exact congrFun (hf.symm.trans hu) 0
    have h₁ := mul_right_cancel₀ hnz hm
    exact hd (by rw [← h₁,Complex.one_im])
  refine ⟨hs _ _ hz he him,hs _ _ (by simp [flip,hz]) hc (by rw [hn]; exact neg_ne_zero.mpr him),?_⟩
  intro hd
  rw [← hd] at hc
  have h₁ : factor ω * z 0 = factor (-ω) * z 0 := congrFun (he.symm.trans hc) 0
  have h₂ := congrArg Complex.im (mul_right_cancel₀ hz h₁)
  exact him (by linarith)

/-- With a single assigned cycle the native equations allow three different
advances. Existence of the selected D1 relative equilibrium is an input. -/
theorem nonselection {h s : ℝ} {x r : Vec} {z : Tri} (hh : 0 < h)
    (ha : aligned x r) (hc : 0 < SC h r) (hs : 0 < s) (hn : A x ≠ 0)
    (he : relative h x z (h * (A x*s))) :
    raw h r ≠ 0 ∧ F h x (radial r) = radial r ∧
    relative h x z (h * (A x*s)) ∧ relative h x (flip z) (-(h * (A x*s))) ∧
    ¬ ∃ predict : ℝ → ℝ, predict (raw h r) = 0 ∧ predict (raw h r) = h * (A x*s) := by
  refine ⟨?_,radial_fixed h hh ha,he,conjugate_rate he,?_⟩
  · rw [raw_normalized ha,response_factor ha]
    exact mul_ne_zero (pow_ne_zero _ hh.ne') (mul_ne_zero hn hc.ne')
  · rintro ⟨f,hf,he'⟩
    exact mul_ne_zero hh.ne' (mul_ne_zero hn hs.ne') (he'.symm.trans hf)

end TriOctagon.ResponseDrift
