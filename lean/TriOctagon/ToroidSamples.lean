module

public import TriOctagon.Toroid

/-! Reconstruction of the doubled-phase intensity, at any fixed observation point. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Toroid
open scoped Real ComplexConjugate

abbrev Triple := ℝ × ℝ × ℝ

def coefficients (U V : ℂ) : Triple :=
  ((‖U‖^2+‖V‖^2)/2,(‖U‖^2-‖V‖^2)/2,-(U*conj V).re)

def value (s : Triple) (a : ℝ) :=
  s.1 + s.2.1*Real.cos (2*a) + s.2.2*Real.sin (2*a)

def samples (a b c : ℝ) (s : Triple) :=
  (value s a,value s b,value s c)

theorem intensity (U V : ℂ) (a : ℝ) :
    ‖U*Real.cos a - V*Real.sin a‖^2 = value (coefficients U V) a := by
  simp only [value,coefficients,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,
    Real.cos_two_mul',Real.sin_two_mul]
  linear_combination (U.re^2+U.im^2+V.re^2+V.im^2)/2 * Real.sin_sq_add_cos_sq a

def specialInverse (p : Triple) : Triple :=
  ((p.1+p.2.2)/2,(p.1-p.2.2)/2,p.2.1-(p.1+p.2.2)/2)

theorem special_recovery (s : Triple) : specialInverse (samples 0 (π/4) (π/2) s) = s := by
  simp [specialInverse,samples,value,show 2*(π/4) = π/2 by ring,
    show 2*(π/2) = π by ring,Real.sin_pi,Real.cos_pi,Prod.ext_iff]
  constructor <;> ring

def X (a b : ℝ) := Real.cos (2*b)-Real.cos (2*a)
def Y (a b : ℝ) := Real.sin (2*b)-Real.sin (2*a)
def determinant (a b c : ℝ) := X a b*Y a c-X a c*Y a b

theorem phase_difference (a b : ℝ) :
    X a b = -2*Real.sin (b-a)*Real.sin (b+a) ∧
    Y a b = 2*Real.sin (b-a)*Real.cos (b+a) := by
  unfold X Y
  rw [show 2*b = (b+a)+(b-a) by ring,show 2*a = (b+a)-(b-a) by ring,
    Real.cos_add (b+a) (b-a),Real.cos_sub (b+a) (b-a),
    Real.sin_add (b+a) (b-a),Real.sin_sub (b+a) (b-a)]
  constructor <;> ring

theorem determinant_identity (a b c : ℝ) :
    determinant a b c = 4*Real.sin (b-a)*Real.sin (c-b)*Real.sin (c-a) := by
  rw [determinant,(phase_difference a b).1,(phase_difference a b).2,
    (phase_difference a c).1,(phase_difference a c).2]
  rw [show c-b = (c+a)-(b+a) by ring, Real.sin_sub (c+a) (b+a)]
  ring

def inverse (a b c : ℝ) (p : Triple) : Triple :=
  let u := ((p.2.1-p.1)*Y a c-(p.2.2-p.1)*Y a b)/determinant a b c
  let v := (X a b*(p.2.2-p.1)-X a c*(p.2.1-p.1))/determinant a b c
  (p.1-u*Real.cos (2*a)-v*Real.sin (2*a),u,v)

theorem known_phase {a b c : ℝ} (hd : determinant a b c ≠ 0) (s : Triple) :
    inverse a b c (samples a b c s) = s := by
  have he (u : ℝ) : value s u-value s a = s.2.1*X a u + s.2.2*Y a u := by
    unfold value X Y; ring
  have h1 : ((value s b-value s a)*Y a c-(value s c-value s a)*Y a b) /
      determinant a b c = s.2.1 := by
    rw [he,he,div_eq_iff hd,determinant]
    ring
  have h2 : (X a b*(value s c-value s a)-X a c*(value s b-value s a)) /
      determinant a b c = s.2.2 := by
    rw [he,he,div_eq_iff hd,determinant]
    ring
  simp only [inverse,samples,h1,h2]
  simp [Prod.ext_iff,value]
  ring

theorem injective_iff (a b c : ℝ) :
    Function.Injective (samples a b c) ↔ determinant a b c ≠ 0 := by
  refine ⟨fun hi hd => ?_,fun hd => Function.LeftInverse.injective (known_phase hd)⟩
  have hk (u v : ℝ) (hb : u*X a b+v*Y a b = 0) (hc : u*X a c+v*Y a c = 0) :
      u = 0 ∧ v = 0 := by
    let z : Triple := (-u*Real.cos (2*a)-v*Real.sin (2*a),u,v)
    have hz : samples a b c z = samples a b c 0 := by
      unfold X Y at hb hc
      simp [samples,value,z,Prod.ext_iff]
      exact ⟨by ring,by linarith,by linarith⟩
    have he := hi hz
    exact ⟨congrArg (fun p : Triple => p.2.1) he,congrArg (fun p : Triple => p.2.2) he⟩
  unfold determinant at hd
  have h1 := hk (Y a b) (-X a b) (by ring) (by linarith)
  have h2 := hk (Y a c) (-X a c) (by linarith) (by ring)
  exact one_ne_zero (hk 1 0 (by linarith [h1.2]) (by linarith [h2.2])).1

theorem distinct_mod_pi (a b c : ℝ) :
    Function.Injective (samples a b c) ↔
      (¬∃ n : ℤ, n*π = b-a) ∧ (¬∃ n : ℤ, n*π = c-b) ∧ (¬∃ n : ℤ, n*π = c-a) := by
  rw [injective_iff,determinant_identity]
  simp [ne_eq,mul_eq_zero,Real.sin_eq_zero_iff,and_assoc]

end TriOctagon.Toroid
