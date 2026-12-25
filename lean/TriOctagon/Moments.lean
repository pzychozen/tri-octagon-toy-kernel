module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Compact temporal encodings

The mean and two complex entries represent five reals. Use the contact
coefficients in the source's exact matrix. The event rule below takes the
completed unit pulse formula, with the common tent factor B left symbolic.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Moments

open Complex (I)
open scoped Real

abbrev Five := ℝ × ℂ × ℂ
def C : ℂ := Real.sqrt 3 / (Real.sqrt 7 : ℂ)
def S : ℂ := 2 / (Real.sqrt 7 : ℂ)
def p := -C + I*S
def m := -C - I*S
def det := p*p - m*m

theorem determinant : det = -8*I*(Real.sqrt 3 : ℂ)/7 := by
  have h7 : (Real.sqrt 7 : ℂ)^2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)
  calc
    det = -8*I*(Real.sqrt 3 : ℂ)/(Real.sqrt 7 : ℂ)^2 := by unfold det p m C S; ring
    _ = _ := by rw [h7]

theorem det_ne : det ≠ 0 := by
  rw [determinant]
  have h : (Real.sqrt 3 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 3 ≠ 0)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h) (by norm_num)

def encode (z : Five) : Five := (z.1, p*z.2.1 + m*z.2.2, m*z.2.1 + p*z.2.2)
def decode (u : Five) : Five := (u.1, (p*u.2.1-m*u.2.2)/det, (p*u.2.2-m*u.2.1)/det)

theorem decode_encode (z : Five) : decode (encode z) = z := by
  rcases z with ⟨a,b,c⟩
  simp only [encode, decode, Prod.mk.injEq, true_and, div_eq_iff det_ne]
  unfold det
  constructor <;> ring

theorem encode_decode (u : Five) : encode (decode u) = u := by
  rcases u with ⟨a,b,c⟩
  simp only [encode, decode, Prod.mk.injEq, true_and]
  have h := det_ne
  constructor <;> field_simp <;> unfold det <;> ring

def fourierEquiv : Five ≃ Five := ⟨encode, decode, decode_encode, encode_decode⟩

theorem same_information (z w : Five) : encode z = encode w ↔ z = w :=
  fourierEquiv.injective.eq_iff

/-- The unchanged mean followed by real and imaginary parts in port order. -/
def components (z : Five) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (z.1, z.2.1.re, z.2.1.im, z.2.2.re, z.2.2.im)

abbrev FiveReal := ℝ × ℝ × ℝ × ℝ × ℝ

def split : Five ≃ FiveReal where
  toFun := components
  invFun := fun z => (z.1, ⟨z.2.1,z.2.2.1⟩, ⟨z.2.2.2.1,z.2.2.2.2⟩)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def realEquiv : FiveReal ≃ FiveReal := split.symm.trans (fourierEquiv.trans split)

theorem five_real (z : Five) : realEquiv (components z) = components (encode z) := rfl

/-- Event at onset d with unit amplitude. -/
def pulse (B d : ℝ) : ℂ := -(B : ℂ)/4 * Complex.exp (-2*(π : ℂ)*I*(d : ℂ))

theorem pulse_shift (B d : ℝ) : pulse B (4+d) = pulse B d := by
  have he : Complex.exp (-4*(2*(π : ℂ)*I)) = 1 := by
    simpa using Complex.exp_int_mul_two_pi_mul_I (-4)
  unfold pulse
  push_cast
  rw [show -2*(π : ℂ)*I*(4+(d : ℂ)) =
    -4*(2*(π : ℂ)*I) + -2*(π : ℂ)*I*(d : ℂ) by ring, Complex.exp_add, he, one_mul]

theorem pulse_quarter (B : ℝ) : pulse B (1/4) = (B : ℂ)*I/4 := by
  unfold pulse
  push_cast
  rw [show -2*(π : ℂ)*I*(1/4) = -(π : ℂ)/2*I by ring, Complex.exp_neg_pi_div_two_mul_I]
  ring

inductive Label where
  | LQ
  | UQ
  deriving DecidableEq
open Label

def pair (B t : ℝ) : Label → Five
  | LQ => (1, pulse B t, pulse B (t+1/4))
  | UQ => (1, pulse B (t+1/4), pulse B t)

def observation (B : ℝ) (first last : Label) : Five × ℝ :=
  (encode (pair B 0 first + pair B 4 last), 4+1/4+1)

def common (B : ℝ) : Five × ℝ :=
  ((2, (B : ℂ)*C*(1-I)/2, (B : ℂ)*C*(1-I)/2), 21/4)

theorem collision (B : ℝ) :
    observation B LQ UQ = common B ∧ observation B UQ LQ = common B := by
  have h4 := pulse_shift B 0
  rw [add_zero] at h4
  have h0 : pulse B 0 = -(B : ℂ)/4 := by simp [pulse]
  simp only [observation, common, encode, pair, Prod.fst_add, Prod.snd_add, zero_add,
    h4, pulse_shift, pulse_quarter, h0, Prod.mk.injEq, p, m]
  repeat' first | constructor | ring

theorem no_latest_decoder (B : ℝ) :
    ¬ ∃ read : Five × ℝ → Label, ∀ first last, read (observation B first last) = last := by
  rintro ⟨read, h⟩
  have ha := h LQ UQ
  have hb := h UQ LQ
  rw [(collision B).1] at ha
  rw [(collision B).2, ha] at hb
  cases hb

end TriOctagon.Moments
