module

public import TriOctagon.PhaseTransport

/-! Amplitude multiplication for arbitrary ungauged jets. The mode
identities are used also on perturbations of the unsynchronized orbit. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real

variable (j : J) (c : Common)

def b₂ := 2*c.M+j.A^2/3
def y₂ := 2*j.X+k*j.A^2
def b₄ := 2*c.U₀+c.M^2+j.X^2/3+2*j.A*c.B/3
def y₄ := 2*c.Us+2*c.M*j.X-k*j.X^2+2*k*j.A*c.B
def v₄ := 2*j.E+2*k*j.X^2+2*j.A*j.D

def commonAmp (a ε : ℝ) (j : J) (c : Common) : Common :=
  ⟨c.M - ε*b₂ j c,
   a*c.Us - ε*(y₄ j c+c.M*y₂ j+j.X*b₂ j c-k*j.X*y₂ j),
   c.U₀ - ε*(b₄ j c+c.M*b₂ j c+j.X*y₂ j/3),
   a*c.B - ε*(j.A*b₂ j c+k*j.A*y₂ j),
   a*c.P - ε*(c.B*b₂ j c+k*c.B*y₂ j+j.A*b₄ j c+k*j.A*y₄ j c),
   c.Q - ε*(j.D*b₂ j c + c.B*y₂ j/3 + j.A*y₄ j c/3 + j.A*v₄ j/3)⟩

variable (φ : ℝ) (i : Site) (a ε : ℝ)

theorem sq₂ : 2*x j c φ i + y j φ i ^2 = b₂ j c + y₂ j*s φ i := by
  unfold x y b₂ y₂
  linear_combination j.A^2 * (table φ i).uu

theorem sq₄ : 2*u j c φ i + x j c φ i ^2 + 2*y j φ i*v j c φ i =
    b₄ j c + y₄ j c*s φ i + v₄ j*sin (3*φ)*q φ i := by
  unfold x y u v b₄ y₄ v₄
  linear_combination j.X^2 * (table φ i).vv + 2*j.A*c.B * (table φ i).uu

theorem ampX : a*x j c φ i + (1-a)*c.M - ε*(2*x j c φ i+y j φ i ^2) =
    x (amplitude a ε j) (commonAmp a ε j c) φ i := by
  rw [sq₂]
  simp only [x,amplitude,commonAmp,y₂]
  ring

theorem ampU : a*u j c φ i + (1-a)*c.U₀ - ε*
    (2*u j c φ i+x j c φ i^2+2*y j φ i*v j c φ i + x j c φ i*(2*x j c φ i+y j φ i^2)) =
    u (amplitude a ε j) (commonAmp a ε j c) φ i := by
  rw [sq₂,sq₄]
  simp only [x,u,amplitude,commonAmp,v₄]
  have hs : 2*k*j.X*y₂ j = 4*k*j.X^2+j.A^2*j.X/3 := by
    unfold y₂
    linear_combination 2*j.A^2*j.X*ksq
  linear_combination -ε*j.X*y₂ j*(table φ i).vv - ε*sin (3*φ)*q φ i*hs

theorem ampV : a*v j c φ i + (1-a)*(j.D*sin (3*φ)) -
    ε*(y j φ i*(2*x j c φ i+y j φ i^2)) =
    v (amplitude a ε j) (commonAmp a ε j c) φ i := by
  rw [sq₂]
  simp only [v,y,amplitude,commonAmp,y₂]
  linear_combination -ε*j.A*(2*j.X+k*j.A^2)*(table φ i).uv

theorem ampW : a*w j c φ i + (1-a)*(c.Q*sin (3*φ)) -
    ε*(y j φ i*(2*u j c φ i+x j c φ i^2+2*y j φ i*v j c φ i) +
      v j c φ i*(2*x j c φ i+y j φ i^2)) =
    w (amplitude a ε j) (commonAmp a ε j c) φ i := by
  rw [sq₂,sq₄]
  simp only [w,y,v,amplitude,commonAmp]
  have hs : j.D*y₂ j+k*j.A*v₄ j =
      2*j.X*j.D+2*k*j.A*j.E+j.A*j.X^2/3+3*k*j.A^2*j.D := by
    unfold y₂ v₄
    linear_combination 2*j.A*j.X^2*ksq
  linear_combination -ε*(c.B*y₂ j+j.A*y₄ j c)*(table φ i).uv -
    ε*j.A*v₄ j*sin (3*φ)*(table φ i).uu - ε*sin (3*φ)*s φ i*hs

end TriOctagon.PhaseResponse
