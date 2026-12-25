module

public import TriOctagon.Graph

/-! Native mean response on the phase-off slice, including all three coefficients. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Delayed
open Native Graph
open scoped ComplexConjugate

def f (k : ℝ) (z : ℂ) := z*((k : ℂ) - (‖z‖ : ℂ)^2)
def u (a d : ℂ) := (conj a*d).re
def L (k : ℝ) (a d : ℂ) := ((k : ℂ) - (‖a‖ : ℂ)^2)*d - 2*(u a d : ℂ)*a
def Q (a d : ℂ) := -(2*(u a d : ℂ)*d + (‖d‖ : ℂ)^2*a)
def C (d : ℂ) := -(‖d‖ : ℂ)^2*d

theorem square (a d : ℂ) (g : ℝ) :
    ‖a + g*d‖^2 = ‖a‖^2 + 2*g*u a d + g^2*‖d‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,u,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem onsite (k g : ℝ) (a d : ℂ) :
    f k (a + g*d) - f k a =
      g*L k a d + (g : ℂ)^2*Q a d + (g : ℂ)^3*C d := by
  unfold f L Q C
  rw [← Complex.ofReal_pow,square]
  push_cast
  ring

def start (e : ℝ) (k : Wells 3) (x : State 3) := fun i => x i + e*f (k i) (x i)

theorem affine (e g : ℝ) (k : Wells 3) (x : State 3) (i : ZMod 3) :
    step e g 0 k x i = start e k x i + g*lap x i := by
  rw [step,sync_off,pre,start,f]
  ring

theorem first_mean (e g : ℝ) (k : Wells 3) (x : State 3) :
    mean (step e g 0 k x) = mean x + e * mean (fun i => f (k i) (x i)) := by
  simp only [mean,total,affine,lap_total,start]
  ring

theorem first_independent (e g : ℝ) (k : Wells 3) (x : State 3) :
    mean (step e g 0 k x) = mean (step e 0 0 k x) := by
  rw [first_mean,first_mean]

theorem second_mean (e g : ℝ) (k : Wells 3) (x : State 3) :
    let a := start e k x
    let d := lap x
    let P₁ := e*mean (fun i => L (k i) (a i) (d i))
    let P₂ := e*mean (fun i => Q (a i) (d i))
    let P₃ := e*mean (fun i => C (d i))
    mean ((step e g 0 k)^[2] x) - mean ((step e 0 0 k)^[2] x) =
      g*P₁ + (g : ℂ)^2*P₂ + (g : ℂ)^3*P₃ := by
  dsimp only
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [first_mean,first_mean e 0,first_independent]
  have eqn (i : ZMod 3) :
      f (k i) (step e g 0 k x i) = f (k i) (step e 0 0 k x i) +
      (g*L (k i) (start e k x i) (lap x i) + (g : ℂ)^2*Q (start e k x i) (lap x i)
        + (g : ℂ)^3*C (lap x i)) := by
    rw [affine,affine,Complex.ofReal_zero,zero_mul,add_zero,← onsite]
    ring
  simp only [mean,total,eqn]
  ring

end TriOctagon.Delayed
