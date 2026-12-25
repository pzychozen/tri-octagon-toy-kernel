module

public import TriOctagon.AngularFrame

/-! Exact lift for Paper F. Instead of discarding the terms after degree five,
use six polynomial functions of t = h². This keeps the common modes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Real Native

structure J where
  C : ℝ
  X : ℝ
  E : ℝ
  A : ℝ
  D : ℝ
  R : ℝ

def re (t S u v : ℝ) (j : J) := j.C + j.X*t*v + j.E*S*t^2*u
def im (t S u v : ℝ) (j : J) := j.A*u + j.D*S*t + j.R*S*t^2*v

def B (t S : ℝ) (j : J) := j.C^2-1 + j.X^2*t^2/3 + j.E^2*S^2*t^4/3 +
  2*j.X*j.E*S^2*t^3/3 + j.A^2*t/3 + j.D^2*S^2*t^3 + j.R^2*S^2*t^5/3 +
  2*j.A*j.R*S^2*t^3/3
def Y (t S : ℝ) (j : J) := 2*j.C*j.X - k*j.X^2*t + k*j.E^2*S^2*t^3 +
  k*j.A^2 - k*j.R^2*S^2*t^4 + 2*j.D*j.R*S^2*t^3
def V (t S : ℝ) (j : J) := 2*j.C*j.E + 2*k*j.X^2 + 2*k*j.X*j.E*t +
  2*j.A*j.D + 2*k*j.R^2*S^2*t^3 + 2*k*j.A*j.R*t

def prod (a ε t S : ℝ) (j : J) (b y v : ℝ) : J := ⟨
  j.C - ε*(j.C*b + j.X*y*t^2/3 + j.E*v*S^2*t^4/3 + (j.X*v+j.E*y)*S^2*t^3/3),
  a*j.X - ε*(j.X*b+j.C*y-k*j.X*y*t+k*j.E*v*S^2*t^3),
  a*j.E - ε*(j.E*b+j.C*v+2*k*j.X*y+k*(j.X*v+j.E*y)*t),
  a*j.A - ε*(j.A*b + k*j.A*y*t + (j.D*v+2*k*j.R*y)*S^2*t^3 + k*j.R*v*S^2*t^4),
  j.D - ε*(j.D*b + j.A*y/3 + j.A*v*t/3 + j.R*y*t^2/3 + j.R*v*S^2*t^3/3),
  a*j.R - ε*(j.R*b+j.D*y+k*j.A*v-k*j.R*y*t)⟩

def nextJ (a ε t S : ℝ) (j : J) := prod a ε t S j (B t S j) (Y t S j) (V t S j)
def init : J := ⟨1,0,0,1,0,0⟩
def lift (a ε t S : ℝ) (n : ℕ) := (nextJ a ε t S)^[n] init

variable {u v S : ℝ}

theorem norm_identity (t : ℝ) (j : J) (h : Table u v S) :
    re t S u v j ^ 2 + t * im t S u v j ^ 2 - 1 =
      B t S j + Y t S j*t*v + V t S j*S*t^2*u := by
  unfold re im B Y V
  linear_combination (j.E^2*S^2*t^4+t*j.A^2)*h.uu +
    (2*j.X*j.E*S*t^3+2*j.A*j.R*S*t^3)*h.uv + (j.X^2*t^2+j.R^2*S^2*t^5)*h.vv

theorem re_prod (a ε t : ℝ) (j : J) (b y w : ℝ) (h : Table u v S) :
    re t S u v (prod a ε t S j b y w) =
      a*re t S u v j + (1-a)*j.C - ε*re t S u v j*(b+y*t*v+w*S*t^2*u) := by
  simp only [re,prod]
  linear_combination (ε*j.E*w*S^2*t^4)*h.uu +
    (ε*(j.X*w+j.E*y)*S*t^3)*h.uv + (ε*j.X*y*t^2)*h.vv

theorem im_prod (a ε t : ℝ) (j : J) (b y w : ℝ) (h : Table u v S) :
    im t S u v (prod a ε t S j b y w) =
      a*im t S u v j + (1-a)*j.D*S*t - ε*im t S u v j*(b+y*t*v+w*S*t^2*u) := by
  simp only [im,prod]
  linear_combination (ε*j.A*w*S*t^2)*h.uu +
    (ε*(j.A*y*t+j.R*w*S^2*t^4))*h.uv + (ε*j.R*y*S*t^3)*h.vv

def state (h φ : ℝ) (j : J) : Tri := fun i =>
  ⟨re (h^2) (sin (3*φ)) (q φ i) (s φ i) j, h*im (h^2) (sin (3*φ)) (q φ i) (s φ i) j⟩

def seed (h φ : ℝ) : Tri := fun i => ⟨1,h*q φ i⟩

theorem mean_state (h φ : ℝ) (j : J) :
    (Graph.total (state h φ j)).re = 3*j.C ∧
    (Graph.total (state h φ j)).im = 3*h*j.D*sin (3*φ)*h^2 := by
  obtain ⟨h₁,h₂,_⟩ := plane φ
  unfold sum at h₁ h₂
  simp only [Graph.total,state,Complex.add_re,Complex.add_im,re,im]
  constructor
  · linear_combination j.X*h^2*h₂ + j.E*sin (3*φ)*h^4*h₁
  · linear_combination h*j.A*h₁ + j.R*sin (3*φ)*h^5*h₂

theorem state_step (g ε h φ : ℝ) (j : J) :
    step ε g 0 1 (state h φ j) = state h φ (nextJ (1-3*g) ε (h^2) (sin (3*φ)) j) := by
  funext i
  simp only [step,sync,kick,zero_mul,turn_zero,pre,Graph.lap_total,Pi.one_apply,
    ← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · norm_num [(mean_state h φ j).1,(mean_state h φ j).2]
    simp only [state,nextJ]
    rw [re_prod _ _ _ _ _ _ _ (table φ i),← norm_identity _ _ (table φ i)]
    ring
  · norm_num [(mean_state h φ j).1,(mean_state h φ j).2]
    simp only [state,nextJ]
    rw [im_prod _ _ _ _ _ _ _ (table φ i),← norm_identity _ _ (table φ i)]
    ring

theorem orbit (g ε h φ : ℝ) (n : ℕ) :
    (step ε g 0 1)^[n] (seed h φ) =
      state h φ (lift (1-3*g) ε (h^2) (sin (3*φ)) n) := by
  induction n with
  | zero => funext i; simp [lift,state,init,seed,re,im]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,state_step]
    simp only [lift,Function.iterate_succ_apply']

end TriOctagon.Angular
