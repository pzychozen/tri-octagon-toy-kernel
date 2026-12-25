module

public import TriOctagon.PhaseScaleTrig

/-! Products preserve the ungauged angular modes of the finite seed expansion. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Real
variable {f d : ℝ → Tri} {j l : J} {c e : Common}

def multiply (j l : J) : J :=
  ⟨1,j.X+l.X-k*j.A*l.A,
    j.E+l.E+2*k*j.X*l.X-j.A*l.D-j.D*l.A,
    j.A+l.A,j.D+l.D+(j.A*l.X+j.X*l.A)/3,
    j.R+l.R+k*(j.A*l.E+j.E*l.A)+j.D*l.X+j.X*l.D⟩

def multiplyC (j l : J) (c e : Common) : Common :=
  ⟨c.M+e.M-j.A*l.A/3,
    c.Us+e.Us+c.M*l.X+j.X*e.M-k*j.X*l.X-k*(j.A*e.B+c.B*l.A),
    c.U₀+e.U₀+c.M*e.M+j.X*l.X/3-(j.A*e.B+c.B*l.A)/3,
    c.B+e.B+j.A*(e.M+k*l.X)+l.A*(c.M+k*j.X),
    c.P+e.P+j.A*(e.U₀+k*e.Us)+l.A*(c.U₀+k*c.Us)+c.B*(e.M+k*l.X)+e.B*(c.M+k*j.X),
    c.Q+e.Q+(j.A*(e.Us+l.E)+l.A*(c.Us+j.E)+c.B*l.X+e.B*j.X)/3+j.D*e.M+l.D*c.M⟩

theorem product (h : Shape f j c φ) (a : Shape d l e φ) :
    Shape (fun t i => f t i * d t i) (multiply j l) (multiplyC j l c e) φ := by
  intro i
  have t := table φ i
  constructor
  · simp only [Complex.mul_re]
    convert ((h i).real.mul (a i).real).sub ((h i).imag.product (a i).imag) using 1
    · ring
    · simp only [x,y,multiplyC,multiply]
      linear_combination j.A*l.A*t.uu
    · simp only [x,y,u,v,multiplyC,multiply]
      linear_combination -j.X*l.X*t.vv + (j.A*e.B+c.B*l.A)*t.uu
  · simp only [Complex.mul_im]
    convert ((a i).imag.mul (h i).real).add ((h i).imag.mul (a i).real) using 1
    · funext r; ring
    · simp only [y,multiply]; ring
    · simp only [x,y,v,multiplyC,multiply]
      linear_combination -(j.A*l.X+j.X*l.A)*t.uv
    · simp only [x,y,u,v,w,multiplyC,multiply]
      linear_combination -(j.A*e.Us+l.A*c.Us+c.B*l.X+e.B*j.X)*t.uv -
        (j.A*l.E+j.E*l.A)*sin (3*φ)*t.uu

variable (α β γ δ : ℝ)
def turnJet : J :=
  ⟨1,-k*α^2/2,k*α^4/72,α,-k*α^3/18,δ+α^5/2160⟩
def turnCommon : Common :=
  ⟨-α^2/6,k*(α^4/48-α*β),α^4/144-α*β/3,β-α^3/12,
    γ-α^2*β/4+α^5/480,k*(-α^2*β/6+α^5/432)⟩

theorem turn_shape {F : ℝ → Vec}
    (h : ∀ i, OddJ (fun t => F t i) (α*q φ i) (β*q φ i)
      (γ*q φ i+δ*sin (3*φ)*s φ i)) :
    Shape (fun t i => Complex.exp ((F t i:ℂ)*Complex.I)) (turnJet α δ) (turnCommon α β γ) φ := by
  intro i
  have ht := table φ i
  simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  constructor
  · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero]
    convert cosine (h i) using 1
    · simp only [x,turnJet,turnCommon]
      linear_combination α^2/2*ht.uu
    · simp only [u,turnJet,turnCommon]
      linear_combination -(α^4*q φ i)/24*third ht + (α*β-α^4/48)*ht.uu
  · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_add,add_zero]
    convert sine (h i) using 1
    · rfl
    · simp only [v,turnJet,turnCommon]
      linear_combination α^3/6*third ht
    · simp only [w,turnJet,turnCommon]
      linear_combination α^2*β/2*third ht - α^5/120*fifth ht

end TriOctagon.PhaseScale
