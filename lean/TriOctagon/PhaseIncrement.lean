module

public import TriOctagon.PhasePowers

/-! First variation of all the ungauged jet coordinates. Read the four
monomials and the angular response only after the vector calculation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real

variable (j : J) (c : Common) (φ : ℝ) (i : Site)

def delta : J := ⟨0,9*k*j.A^2,9*j.A*j.D,-9*j.A,-3*j.A*j.X,d₅ j-9*k*j.A*j.E⟩
def commonDelta : Common := ⟨3*j.A^2, k*(9*j.A*c.B-j.A*h₃ j c),
  (9*j.A*c.B-j.A*h₃ j c)/3, h₃ j c - 9*j.A*(c.M+k*j.X),
  h₅ j c + h₃ j c*(c.M+k*j.X)-9*j.A*(c.U₀+k*c.Us),
  h₃ j c*j.X/3-3*j.A*(c.Us+j.E)⟩

theorem dy : H₁ j φ i = y (delta j) φ i := H1 j φ i

theorem dx : -y j φ i * H₁ j φ i = x (delta j) (commonDelta j c) φ i := by
  rw [H1]
  simp only [y,x,commonDelta,delta]
  linear_combination 9*j.A^2*(table φ i).uu

theorem dv : H₃ j c φ i + x j c φ i * H₁ j φ i =
    v (delta j) (commonDelta j c) φ i := by
  rw [H1,H3]
  simp only [x,v,commonDelta,delta]
  linear_combination -9*j.A*j.X*(table φ i).uv

theorem du : -y j φ i * H₃ j c φ i - v j c φ i * H₁ j φ i =
    u (delta j) (commonDelta j c) φ i := by
  rw [H1,H3]
  simp only [u,y,v,commonDelta,delta]
  linear_combination (9*j.A*c.B-j.A*h₃ j c)*(table φ i).uu

theorem dw : H₅ j c φ i + x j c φ i * H₃ j c φ i + u j c φ i * H₁ j φ i =
    w (delta j) (commonDelta j c) φ i := by
  rw [H1,H3,H5]
  simp only [w,x,u,commonDelta,delta]
  linear_combination (j.X*h₃ j c-9*j.A*c.Us)*(table φ i).uv -
    9*j.A*j.E*sin (3*φ)*(table φ i).uu

def dF := (delta j).E + (delta j).A*j.D + j.A*(delta j).D
def dK := (delta j).R - (delta j).X*j.D - j.X*(delta j).D
def dκ := dK j / (2*j.A) - (j.R-j.X*j.D)*(delta j).A / (2*j.A^2)

theorem phase_F : dF j = -3*j.A^2*j.X := by
  simp only [dF,delta]
  ring

theorem phase_K : dK j = -9*(j.R-j.X*j.D) - 3*k*j.X*j.A^3 + 47*j.A^5/16 := by
  simp only [dK,delta,d₅,R₅]
  ring

theorem phase_angle (ha : j.A ≠ 0) :
    dκ j = -3*k*j.X*j.A^2/2 + 47*j.A^4/32 := by
  rw [dκ,phase_K]
  simp only [delta]
  field_simp
  ring

def vector : Z := (j.A^4,k*j.A^2*j.X,j.X^2,k*(j.E+j.A*j.D))
def dVector : Z :=
  (4*j.A^3*(delta j).A, k*(2*j.A*(delta j).A*j.X+j.A^2*(delta j).X),
    2*j.X*(delta j).X, k*dF j)

theorem phase_rows : dVector j = Ps (vector j) := by
  simp only [dVector,phase_F,delta,vector,Ps,Prod.mk.injEq]
  refine ⟨by ring,?_,by ring,by ring⟩
  linear_combination 9*j.A^4*ksq

theorem angle_row (ha : j.A ≠ 0) : dκ j = Ls (vector j) := by
  rw [phase_angle j ha,Ls,vector]
  ring

theorem after_amplitude {a : ℝ} (ha : a ≠ 0) (ε : ℝ) (n : ℕ) :
    dVector (jet a ε (n+1)) = Ps (T a ε (z a ε n)) ∧
    dκ (jet a ε (n+1)) = Ls (T a ε (z a ε n)) := by
  have hh : (jet a ε (n+1)).A ≠ 0 := by rw [(leading _ _ _).2]; exact pow_ne_zero _ ha
  rw [phase_rows,angle_row _ hh,← system]
  exact ⟨rfl,rfl⟩

theorem single {a : ℝ} (ha : a ≠ 0) (ε : ℝ) :
    dκ (jet a ε 1) = ε*a^2/4 + 47*a^4/32 := by
  rw [(after_amplitude ha ε 0).2,z_initial]
  simp only [Ls,T,z₀]
  ring

end TriOctagon.PhaseResponse
