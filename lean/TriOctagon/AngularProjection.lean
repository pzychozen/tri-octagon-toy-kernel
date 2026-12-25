module

public import TriOctagon.AngularLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! Paper F (18),(19),(31),(32). Exact signed projections, before taking h → 0. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Real Native

def triple (x y z : Vec) := (x 1*y 2-x 2*y 1)*z 0 +
  (x 2*y 0-x 0*y 2)*z 1 + (x 0*y 1-x 1*y 0)*z 2
def measure (w : Tri) (z : Vec) := triple (fun i => (w i).re) (fun i => (w i).im) z
def angle (w : Tri) (φ : ℝ) :=
  arctan (-measure w (q φ) / measure w (perp φ))

def K (j : J) := j.C*j.R-j.X*j.D
def H (t S : ℝ) (j : J) := j.C*j.A - j.D*j.E*S^2*t^3 + K j*S^2*t^2

theorem triple_plane (x y z : Vec) (hz : sum z = 0) :
    triple x y z = (sum x*spin y z - sum y*spin x z)/3 := by
  unfold sum at hz
  unfold sum triple spin
  linear_combination ((x 1*y 2-x 2*y 1)+(x 2*y 0-x 0*y 2)+(x 0*y 1-x 1*y 0))/3*hz

theorem measure_plane (h φ : ℝ) (j : J) (z : Vec) (hz : sum z = 0) :
    measure (state h φ j) z =
      h*((j.C*j.A-j.D*j.E*sin (3*φ)^2*h^6)*spin (q φ) z +
        K j*sin (3*φ)*h^4*spin (s φ) z) := by
  rw [measure,triple_plane _ _ _ hz]
  have h₁ : sum (fun i => (state h φ j i).re) = 3*j.C := (mean_state h φ j).1
  have h₂ : sum (fun i => (state h φ j i).im) = 3*h*j.D*sin (3*φ)*h^2 :=
    (mean_state h φ j).2
  rw [h₁,h₂]
  simp only [state,re,im,K,spin]
  ring

theorem denominator (h φ : ℝ) (j : J) :
    measure (state h φ j) (perp φ) = √3*h*H (h^2) (sin (3*φ)) j := by
  rw [measure_plane h φ j _ (plane φ).2.2,(spin_perp φ).1,(spin_perp φ).2,H]
  ring

theorem numerator (h φ : ℝ) (j : J) :
    -measure (state h φ j) (q φ) = √3*h^5*K j*sin (6*φ)/2 := by
  rw [measure_plane h φ j _ (plane φ).1,(spin_q φ).1,(spin_q φ).2,
    show 6*φ = 2*(3*φ) by ring,sin_two_mul]
  ring

theorem exact_angle (h φ : ℝ) (j : J) :
    angle (state h φ j) φ =
      arctan (h^4 * (K j * sin (6*φ) / (2 * H (h^2) (sin (3*φ)) j))) := by
  rw [angle,numerator,denominator]
  by_cases hh : h = 0
  · simp [hh]
  congr 1
  rw [show √3*h^5*K j*sin (6*φ)/2 = (√3*h)*(h^4*K j*sin (6*φ)/2) by ring,
    mul_div_mul_left _ _ (by positivity : √3*h ≠ 0)]
  ring

def jet (a ε : ℝ) (n : ℕ) := lift a ε 0 0 n
def κ (a ε : ℝ) (n : ℕ) := K (jet a ε n)/(2*a^n)

theorem lift_zero (a ε S : ℝ) (n : ℕ) : lift a ε 0 S n = jet a ε n := by
  have he : nextJ a ε 0 S = nextJ a ε 0 0 := by
    funext j
    simp [nextJ,prod,Y,V,B]
  rw [jet,lift,lift,he]

theorem leading (a ε : ℝ) (n : ℕ) : (jet a ε n).C = 1 ∧ (jet a ε n).A = a^n := by
  induction n with
  | zero => simp [jet,lift,init]
  | succ n ih =>
    have h : jet a ε (n+1) = nextJ a ε 0 0 (jet a ε n) := by
      simp only [jet,lift,Function.iterate_succ_apply']
    rw [h]
    simp [nextJ,prod,Y,V,B,ih.1,ih.2,pow_succ',mul_comm]

theorem base_denominator (a ε S : ℝ) (n : ℕ) :
    H 0 S (lift a ε 0 S n) = a^n := by
  simp [lift_zero,H,(leading a ε n).1,(leading a ε n).2]

/-- Closed subsystem of (31). M and B are absent only after simplifying
the full six-function polynomial evolution. -/
theorem recurrence (a ε : ℝ) (n : ℕ) :
    let j := jet a ε n
    let w := jet a ε (n+1)
    w.X = (a-2*ε)*j.X - ε*k*j.A^2 ∧
    w.D = j.D - ε*(2*j.A*j.X/3 + k*j.A^3/3) ∧
    w.E = (a-2*ε)*j.E - ε*(6*k*j.X^2 + 2*j.A*j.D + j.A^2*j.X/3) ∧
    w.R = a*j.R - ε*(2*j.X*j.D + 2*k*j.A*j.E + j.A*j.X^2/3 + 3*k*j.A^2*j.D) := by
  have h : jet a ε (n+1) = nextJ a ε 0 0 (jet a ε n) := by
    simp only [jet,lift,Function.iterate_succ_apply']
  simp only [h,nextJ,prod,Y,V,B,(leading a ε n).1]
  refine ⟨by ring,by ring,?_,?_⟩
  · linear_combination -2*ε*(jet a ε n).A^2*(jet a ε n).X*ksq
  · linear_combination -2*ε*(jet a ε n).A*(jet a ε n).X^2*ksq

end TriOctagon.Angular
