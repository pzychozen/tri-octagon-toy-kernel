module

public import TriOctagon.DriftScaling

/-! DRIFT D39–D40. The exact weighted balances and the independent
third-order coefficient check using D1's lower-order state corrections. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Native
open scoped Real ComplexConjugate

theorem real_pairing (ε g : ℝ) (k : Vec) (z : Tri) :
    ∑ i, (conj (z i) * Native.pre ε g k z i).im = 0 := by
  simp only [NormalForms.sum3,Native.pre,Graph.lap_total,Graph.total,
    Complex.mul_im,Complex.mul_re,Complex.add_im,Complex.add_re,Complex.sub_im,
    Complex.sub_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,← Complex.ofReal_pow,Complex.im_ofNat,Complex.re_ofNat]
  ring

theorem stage_angle {v z : ℂ} {ω δ : ℝ} (h : Native.turn v δ = factor ω * z) :
    (conj z * v).im = ‖z‖^2 * Real.sin (ω - δ) := by
  have he : v = z * factor (ω - δ) := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero ((δ:ℂ) * Complex.I))
    rw [mul_assoc,factor,← Complex.exp_add,← add_mul,← Complex.ofReal_add,sub_add_cancel,
      mul_comm z]
    exact h
  rw [he,← mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,factor,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re,Complex.exp_ofReal_mul_I_im,zero_mul,add_zero]

def nativeKick (h : ℝ) (x : Vec) (z : Tri) (i : Site) :=
  Native.kick (h/30) (Native.pre h (h/6) (1+x) z) i

theorem finite_balance {x : Vec} {h ω : ℝ} {z : Tri} (he : relative h x z ω) :
    ∑ i, ‖z i‖^2 * Real.sin
      (ω - nativeKick h x z i) = 0 := by
  refine Eq.trans (b := ∑ i, (conj (z i) * Native.pre h (h/6) (1+x) z i).im) ?_
    (real_pairing _ _ _ _)
  apply Finset.sum_congr rfl
  intro i _
  exact (stage_angle (v := Native.pre h (h/6) (1+x) z i) (z := z i)
    (ω := ω) (δ := nativeKick h x z i) (congrFun he i)).symm

def generatorField (x : Vec) (z : Tri) : Tri := fun i =>
  Native.pre 1 (1/6) (1+x) z i - z i + Complex.I * z i * (Native.kick (1/30) z i : ℂ)

theorem generator_balance {x : Vec} {ν : ℝ} {z : Tri}
    (he : ∀ i, generatorField x z i = Complex.I * ν * z i) :
    ν * (∑ i, ‖z i‖^2) = ∑ i, ‖z i‖^2 * Native.kick (1/30) z i := by
  have hi (i : Site) :
      (conj (z i) * Native.pre 1 (1/6) (1+x) z i).im =
        ν*‖z i‖^2 - ‖z i‖^2 * Native.kick (1/30) z i := by
    have hh := congrArg (fun t : ℂ => (conj (z i)*t).im) (he i)
    simp only [generatorField,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_im,Complex.conj_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply] at hh ⊢
    linarith only [hh]
  have h := real_pairing 1 (1/6) (1+x) z
  simp only [hi,Finset.sum_sub_distrib,← Finset.mul_sum] at h
  exact sub_eq_zero.mp h

/-- Cubic moment from ordinary Taylor coefficients. With d₁=(a,-2a,a)
and d₂=(b,0,-b), the sum of all third-order kick coefficients vanishes.
The common factor 1/2 in the three reference intensities cancels. -/
def weightedThird (h u v y w a b : ℝ) :=
  (2*((2*y + u^2 + v^2) - (2*w + 4*v^2))*a + 4*u*b + h^2*a^3)/3

/-- Substitution of DA2–DA3 into the phase balance, avoiding third-order
state coefficients. a and b solve the first two projected kick equations. -/
def lowerJet (h : ℝ) :=
  let d := 3*h-1
  let u := -(3*h+2)/d
  let v := √3*(3*h-10)/(3*d)
  let y := -(108*h^3+27*h^2+828*h-760)/(6*d^3)
  let w := -(54*h^3-270*h^2-261*h+592)/(3*d^3)
  let f := -√3*(3*h-10)*(45*h-68)/(2*d^3)
  let a := -3*v/(10-3*h)
  let b := -3*(f-u*v)/(10-3*h)
  weightedThird h u v y w a b

set_option maxHeartbeats 1200000 in
theorem lowerJet_coefficient {h : ℝ} (hh : h ∈ rangeH) :
    lowerJet h = 2*cD h := by
  have hd : 3*h-1 ≠ 0 := by linarith [hh.2]
  have hv : 3*h-10 ≠ 0 := by linarith [hh.2]
  simp only [lowerJet,weightedThird,cD,show 1-3*h = -(3*h-1) by ring,
    show 10-3*h = -(3*h-10) by ring]
  field_simp [hd,hv]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [show -10+h*123-h^2*576+h^3*1242-h^4*1134+h^5*243 =
      (3*h-1)^4*(3*h-10) by ring,
      show -1+h*9-h^2*27+h^3*27 = (3*h-1)^3 by ring]
  have hi : ((3*h-1)^3)⁻¹ = ((3*h-1)^4*(3*h-10))⁻¹*((3*h-1)*(3*h-10)) := by
    rw [← one_div,← one_div,div_mul_eq_mul_div]
    field_simp
  rw [hi]
  ring

end TriOctagon.ResponseDrift
