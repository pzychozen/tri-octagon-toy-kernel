module

public import TriOctagon.LoopWork
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue

/-! The exchange-only native coordinates in an oriented orthonormal basis
ending in the kernel axis e. There is no claim of dynamical reachability. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Capacity
open Complex

abbrev Vec := ℂ × ℂ × ℂ
def Z (x : Vec) := x.1^2+x.2.1^2+x.2.2^2
def stock (x : Vec) := ‖x.1‖^2+‖x.2.1‖^2+‖x.2.2‖^2
def h (x : Vec) := ‖x.2.2‖^2
def J (x : Vec) := stock x - 2*h x

theorem floor_bound (x : Vec) : max ‖Z x‖ (J x) ≤ stock x ∧ -‖Z x‖ ≤ J x := by
  have h₁ := norm_add_le (x.1^2) (x.2.1^2)
  have h₂ := norm_add_le (x.1^2 + x.2.1^2) (x.2.2^2)
  have h₃ := norm_sub_le (Z x) (x.1^2 + x.2.1^2)
  unfold Z at *
  rw [add_sub_cancel_left] at h₃
  simp only [norm_pow] at h₁ h₂ h₃
  unfold J stock h
  exact ⟨max_le (by linarith) (by linarith [sq_nonneg ‖x.2.2‖]),by linarith⟩

theorem half_angle (z : ℂ) : ∃ g : ℂ, ‖g‖ = 1 ∧ g^2*↑‖z‖ = z := by
  refine ⟨exp (↑(z.arg/2)*I),norm_exp_ofReal_mul_I _,?_⟩
  rw [sq,← exp_add,show (↑(z.arg/2):ℂ)*I+↑(z.arg/2)*I = ↑z.arg*I by push_cast;ring,
    mul_comm,norm_mul_exp_arg_mul_I]

private theorem scale {g : ℂ} (hg : ‖g‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    (g*↑(Real.sqrt r))^2 = g^2*(r:ℂ) ∧ ‖g*↑(Real.sqrt r)‖^2 = r := by
  rw [mul_pow,← ofReal_pow,Real.sq_sqrt hr,norm_mul,hg,one_mul,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hr]
  trivial

theorem attained (z : ℂ) (j : ℝ) (hj : -‖z‖ ≤ j) :
    ∃ x : Vec, Z x = z ∧ J x = j ∧ stock x = max ‖z‖ j := by
  obtain ⟨g,hg,he⟩ := half_angle z
  obtain ⟨a,b⟩ := scale hg (show 0 ≤ (‖z‖+j)/2 by linarith)
  rcases le_total j ‖z‖ with hj'|hj'
  · obtain ⟨c,d⟩ := scale hg (show 0 ≤ (‖z‖-j)/2 by linarith)
    refine ⟨(g*↑(Real.sqrt ((‖z‖+j)/2)),0,g*↑(Real.sqrt ((‖z‖-j)/2))),?_⟩
    simp only [Z,J,stock,h,a,b,c,d,norm_zero,max_eq_left hj']
    refine ⟨?_,by ring,by ring⟩
    push_cast
    linear_combination he
  · obtain ⟨c,d⟩ := scale hg (show 0 ≤ (j-‖z‖)/2 by linarith)
    refine ⟨(g*↑(Real.sqrt ((‖z‖+j)/2)),I*(g*↑(Real.sqrt ((j-‖z‖)/2))),0),?_⟩
    simp only [Z,J,stock,h,a,b,mul_pow I,I_sq,c,norm_mul I,norm_I,one_mul,d,norm_zero,
      max_eq_right hj']
    refine ⟨?_,by ring,by ring⟩
    push_cast
    linear_combination he

theorem feasible (z : ℂ) (j : ℝ) : (∃ x, Z x = z ∧ J x = j) ↔ -‖z‖ ≤ j := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact (floor_bound x).2
  · intro h
    obtain ⟨x,a,b,_⟩ := attained z j h
    exact ⟨x,a,b⟩

theorem least (z : ℂ) (j : ℝ) (hj : -‖z‖ ≤ j) :
    IsLeast {r | ∃ x, Z x = z ∧ J x = j ∧ stock x = r} (max ‖z‖ j) := by
  refine ⟨attained z j hj,?_⟩
  rintro _ ⟨x,rfl,rfl,rfl⟩
  exact (floor_bound x).1

/-- u,v include μ. The third component of μ Kᵀy vanishes in this frame. -/
structure Exchange (x : ℝ → Vec) (u v : ℝ → ℝ) : Prop where
  a : ∀ t, HasDerivAt (fun s => (x s).1) (-I*(v t)* (x t).2.2) t
  b : ∀ t, HasDerivAt (fun s => (x s).2.1) (I*(u t)* (x t).2.2) t
  c : ∀ t, HasDerivAt (fun s => (x s).2.2) (-I*(u t*(x t).2.1-v t*(x t).1)) t

variable {x : ℝ → Vec} {u v : ℝ → ℝ}

theorem bilinear (hx : Exchange x u v) (s t : ℝ) : Z (x s) = Z (x t) := by
  have hd (r : ℝ) : HasDerivAt (fun k => Z (x k)) 0 r := by
    convert (((hx.a r).pow 2).add ((hx.b r).pow 2)).add ((hx.c r).pow 2) using 1
    · rfl
    norm_num
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

def signed (y : Vec) := y.1*star y.1 + y.2.1*star y.2.1 - y.2.2*star y.2.2

theorem real_form (y : Vec) : signed y = (J y : ℂ) := by
  simp only [signed,J,h,stock,Complex.star_def,mul_conj,Complex.sq_norm]
  push_cast
  ring

theorem projection (hx : Exchange x u v) (s t : ℝ) : J (x s) = J (x t) := by
  have hd (r : ℝ) : HasDerivAt (fun k => signed (x k)) 0 r := by
    convert (((hx.a r).mul (hx.a r).star).add ((hx.b r).mul (hx.b r).star)).sub
      ((hx.c r).mul (hx.c r).star) using 1
    · rfl
    simp only [Complex.star_def,map_mul,map_neg,map_sub,conj_I,conj_ofReal]
    ring
  apply ofReal_injective
  rw [← real_form,← real_form]
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s t

theorem ceiling (hx : Exchange x u v) (s t : ℝ) {α : ℝ} (hα : 0 < α) :
    α/2*(stock (x s)-stock (x t)) = α*(h (x s)-h (x t)) ∧
    α/2*(stock (x s)-stock (x t)) ≤ α/2*(stock (x s)-max ‖Z (x s)‖ (J (x s))) ∧
    α/2*(stock (x s)-max ‖Z (x s)‖ (J (x s))) =
      min (α/2*(stock (x s)-‖Z (x s)‖)) (α*h (x s)) := by
  have eq := projection hx s t
  refine ⟨?_,?_,?_⟩
  · unfold J at eq
    linear_combination α/2*eq
  · rw [eq,bilinear hx s t]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (floor_bound (x t)).1 _) (by positivity)
  · have b : α*h (x s) = α/2*(stock (x s)-J (x s)) := by unfold J; ring
    rw [b]
    rcases le_total ‖Z (x s)‖ (J (x s)) with H|H
    · rw [max_eq_right H,min_eq_right (mul_le_mul_of_nonneg_left
        (sub_le_sub_left H _) (by positivity))]
    · rw [max_eq_left H,min_eq_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left H _) (by positivity))]

end TriOctagon.Capacity
