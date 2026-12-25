module

public import TriOctagon.PhaseTrace

/-! Full amplitude-updated jet without imposing a common-phase gauge.
The extra six coefficients complete the ungauged jet of Supplement F §7. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real

structure Common where
  M : ℝ
  Us : ℝ
  U₀ : ℝ
  B : ℝ
  P : ℝ
  Q : ℝ

variable (j : J) (c : Common) (φ : ℝ) (i : Site)
def x := c.M + j.X*s φ i
def y := j.A*q φ i
def u := c.U₀ + c.Us*s φ i + j.E*sin (3*φ)*q φ i
def v := c.B*q φ i + j.D*sin (3*φ)
def w := c.P*q φ i + c.Q*sin (3*φ) + j.R*sin (3*φ)*s φ i
def p₃ := v j c φ i - x j c φ i * y j φ i - y j φ i ^ 3 / 3
def p₅ :=
  w j c φ i - x j c φ i * v j c φ i +
  ((x j c φ i)^2-u j c φ i) * y j φ i - (y j φ i)^2*v j c φ i +
  x j c φ i*(y j φ i)^3 + (y j φ i)^5/5

def B₃ := c.B-j.A*c.M-k*j.A*j.X-j.A^3/6
def D₃ := j.D-j.A*j.X/3-k*j.A^3/9

def P₅ := c.P - c.M*c.B - k*j.X*c.B +
  j.A*(c.M^2+2*k*c.M*j.X+j.X^2/6-c.U₀-k*c.Us) -
  j.A^2*c.B/2 + j.A^3*(c.M+k*j.X)/2 + j.A^5/20
def Q₅ := c.Q - c.M*j.D - j.X*c.B/3 +
  j.A*(2*c.M*j.X+k*j.X^2-c.Us-j.E)/3 -
  j.A^2*(k*c.B+j.D)/3 + j.A^3*(k*c.M/3+j.X/6) + k*j.A^5/18
def R₅ := j.R - j.X*j.D + j.A*(j.X^2/3-k*j.E) -
  k*j.A^2*j.D + k*j.X*j.A^3/3 + j.A^5/90

theorem p3 (j : J) (c : Common) (φ : ℝ) (i : Site) :
    p₃ j c φ i = B₃ j c*q φ i + D₃ j*sin (3*φ) := by
  unfold p₃ y x v B₃ D₃
  linear_combination -j.A*j.X*(table φ i).uv - j.A^3/3*third (table φ i)

theorem qss {a b S : ℝ} (h : Table a b S) :
    a*b^2 = a/6+k*S/3+S*b/3 := by
  linear_combination a*h.vv - k*h.uv + 2*k*S*h.uu + (2*S*b-a)*ksq

theorem p5 (j : J) (c : Common) (φ : ℝ) (i : Site) :
    p₅ j c φ i = P₅ j c*q φ i + Q₅ j c*sin (3*φ) + R₅ j*sin (3*φ)*s φ i := by
  unfold p₅ x y u v w P₅ Q₅ R₅
  have ht := table φ i
  linear_combination j.A^5/5*fifth ht +
    (j.A^3*(c.M+j.X*s φ i)-j.A^2*c.B)*third ht +
    (-j.A*j.E-j.A^2*j.D)*sin (3*φ)*ht.uu + j.A*j.X^2*qss ht +
    (-j.X*c.B+j.A*(2*c.M*j.X-c.Us)+j.A^3*j.X/2)*ht.uv

def diff (z : Vec) (i l : Site) := z l - z i
def H₁ := 3*sum (diff (y j φ) i)
def H₃ := 3*sum (diff (p₃ j c φ) i) - 9/2*sum (fun l => diff (y j φ) i l ^ 3)
def H₅ := 3*sum (diff (p₅ j c φ) i) -
  27/2 * sum (fun l => diff (y j φ) i l ^ 2 * diff (p₃ j c φ) i l) +
  81/40*sum (fun l => diff (y j φ) i l ^ 5)

def h₃ := -9 * B₃ j c + 81/4 * j.A^3
def h₅ := -9 * P₅ j c + 243/4 * j.A^2*B₃ j c - 2673/160 * j.A^5
def d₅ := -9 * R₅ j + 243/80 * j.A^5

theorem H1 : H₁ j φ i = -9*j.A*q φ i := by
  have hp := (plane φ).1
  unfold H₁ diff y sum
  unfold sum at hp
  linear_combination 3*j.A*hp

theorem H3 : H₃ j c φ i = h₃ j c*q φ i := by
  have hp := (plane φ).1
  have hm := power3 φ i
  unfold sum at hp hm
  simp only [H₃,h₃,diff,y,sum,p3]
  linear_combination 3*B₃ j c*hp - 9/2*j.A^3*hm

theorem H5 : H₅ j c φ i = h₅ j c*q φ i + d₅ j*sin (3*φ)*s φ i := by
  obtain ⟨ha,hb,_⟩ := plane φ
  have hm := power3 φ i
  have hn := power5 φ i
  unfold sum at ha hb hm hn
  simp only [H₅,h₅,d₅,diff,y,sum,p3,p5]
  linear_combination 3*P₅ j c*ha + 3*R₅ j*sin (3*φ)*hb -
    27/2*j.A^2*B₃ j c*hm + 81/40*j.A^5*hn

end TriOctagon.PhaseResponse
