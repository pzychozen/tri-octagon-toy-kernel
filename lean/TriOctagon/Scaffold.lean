module

public import TriOctagon.Crystal
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-! Paper D §§6–8. A connector is a measurement segment.
All six calculations use the printed coordinates after 1/√3 = √3/3. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Scaffold
open Crystal

def radius (s g : ℝ) := Real.sqrt 3 * (s+2*g) / 6
def gap (s p : ℝ) := Real.sqrt 3 * p - s/2

def H (s g : ℝ) : Fin 6 → XY :=
  ![(radius s g,-s/2), (radius s g,s/2),
    (Real.sqrt 3*(s-g)/6,(s+g)/2), (-Real.sqrt 3*(2*s+g)/6,g/2),
    (-Real.sqrt 3*(2*s+g)/6,-g/2), (Real.sqrt 3*(s-g)/6,-(s+g)/2)]

def edge (s g : ℝ) (i : Fin 6) := H s g (i+1) - H s g i
def len (s g : ℝ) : Fin 6 → ℝ := ![s,g,s,g,s,g]
def dot (a b : XY) := a.1*b.1 + a.2*b.2
def det (a b : XY) := a.1*b.2 - a.2*b.1

theorem recover (s g : ℝ) : gap s (radius s g) = g := by
  unfold gap radius
  linear_combination ((s+2*g)/6) * sqrt_three_sq

theorem radius_sq (s g : ℝ) (i : Fin 6) :
    sqRadius (H s g i) = (s^2+s*g+g^2)/3 := by
  fin_cases i <;> norm_num [sqRadius,H,radius,div_pow,mul_pow,sqrt_three_sq] <;> ring

private theorem d (s g : ℝ) :
    edge s g = ![(0,s),(-Real.sqrt 3*g/2,g/2),(-Real.sqrt 3*s/2,-s/2),
        (0,-g),(Real.sqrt 3*s/2,-s/2),(Real.sqrt 3*g/2,g/2)] := by
  funext i
  fin_cases i <;> apply Prod.ext <;> norm_num [edge,H,radius,Fin.reduceFinMk] <;> ring

theorem lengths (s g : ℝ) (i : Fin 6) : sqRadius (edge s g i) = len s g i ^ 2 := by
  rw [d]
  fin_cases i <;> norm_num [len,sqRadius,div_pow,mul_pow,sqrt_three_sq] <;> ring

theorem turns (s g : ℝ) (i : Fin 6) :
    dot (edge s g i) (edge s g (i+1)) = s*g/2 ∧
    det (edge s g i) (edge s g (i+1)) = Real.sqrt 3*s*g/2 := by
  rw [d]
  fin_cases i <;> constructor <;> norm_num [dot,det] <;> ring_nf <;>
    rw [sqrt_three_sq] <;> ring

def EqualSides (s g : ℝ) := ∀ i, sqRadius (edge s g i) = s^2

theorem equilateral_iff {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    EqualSides s g ↔ g = s := by
  constructor
  · intro h
    have e := h 1
    rw [lengths] at e
    exact (sq_eq_sq₀ hg.le hs.le).mp e
  · rintro rfl i
    rw [lengths]
    fin_cases i <;> rfl

theorem regular_radius {s g : ℝ} (hs : 0 < s) (hg : 0 < g) :
    EqualSides s g ↔ radius s g = Real.sqrt 3*s/2 := by
  rw [equilateral_iff hs hg]
  constructor
  · intro h; rw [h,radius]; ring
  · intro h
    apply mul_left_cancel₀ (show Real.sqrt 3 ≠ 0 by positivity)
    unfold radius at h
    linarith

theorem width_one :
    let s := Real.sqrt 2 - 1
    let p := Real.sqrt 3 / 6
    gap s p * Real.sqrt 2 = s ∧ 0 < gap s p ∧ gap s p ≠ s := by
  dsimp only
  have h : Real.sqrt 2 > 1 := by nlinarith [sqrt_two_sq,Real.sqrt_nonneg 2]
  have hg : gap (Real.sqrt 2-1) (Real.sqrt 3/6) = 1-Real.sqrt 2/2 := by
    unfold gap
    linarith [sqrt_three_sq]
  rw [hg]
  exact ⟨by nlinarith [sqrt_two_sq], by nlinarith [sqrt_two_sq], by
    intro he
    have hv : Real.sqrt 2 = 4/3 := by linarith
    have heq := sqrt_two_sq
    rw [hv] at heq
    norm_num at heq⟩

theorem irregular : ¬ EqualSides 2 1 := by
  rw [equilateral_iff (by norm_num) (by norm_num)]
  norm_num

end TriOctagon.Scaffold
