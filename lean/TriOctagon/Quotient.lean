module

public import TriOctagon.Balance
public import Mathlib.Analysis.Real.Sqrt

/-! NRG §7. Quotient coordinates are x₁−x₃ and x₂−x₃.
The Euclidean sum-zero plane need not be invariant. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Balance

def h (a b c : ℝ) := (a+b+c)*(1/a+1/b+1/c)-3
def t (a b c : ℝ) := (a+b+c)*(a^2+b^2+c^2)/(a*b*c)
def A (a b c : ℝ) := (a+b+c)/a - 1 + a/c
def B (a b c : ℝ) := b/c-b/a
def C (a b c : ℝ) := a/c-a/b
def D (a b c : ℝ) := (a+b+c)/b - 1 + b/c
def pre (g a b c x y z : ℝ) := x + g/a*(b*(y-x)+c*(z-x))
def kicked (l x y z : ℝ) := x+l*(y+z-2*x)

variable {a b c : ℝ}

theorem entry_from_stages (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (g l : ℝ) :
    kicked l (pre g a b c 0 1 0) (pre g b c a 1 0 0) (pre g c a b 0 0 1) =
      entry g l a b c := by
  unfold kicked pre entry
  field_simp
  ring

theorem differences (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (g l x y z : ℝ) :
    let X := pre g a b c x y z
    let Y := pre g b c a y z x
    let Z := pre g c a b z x y
    let d := 1-3*l
    kicked l X Y Z - kicked l Z X Y =
      d*((1-g*A a b c)*(x-z)-g*B a b c*(y-z)) ∧
    kicked l Y Z X - kicked l Z X Y =
      d*(-g*C a b c*(x-z)+(1-g*D a b c)*(y-z)) := by
  simp only [kicked,pre,A,B,C,D]
  constructor <;> field_simp <;> ring

theorem invariants (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    A a b c + D a b c = h a b c ∧
    A a b c * D a b c - B a b c * C a b c = t a b c := by
  unfold A B C D h t
  constructor <;> field_simp <;> ring

theorem quotient_poly (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (g d x : ℝ) :
    (x-d*(1-g*A a b c))*(x-d*(1-g*D a b c)) -
      (-d*g*B a b c)*(-d*g*C a b c) =
      x^2-d*(2-g*h a b c)*x+d^2*(1-g*h a b c+g^2*t a b c) := by
  obtain ⟨ht,hd⟩ := invariants ha hb hc
  rw [← ht,← hd]
  ring

/-- This metric is positive definite but its cross coefficient is negative. -/
def w (a b c : ℝ) := a^2*(b^2+c^2)
def z (a b : ℝ) := -(a*b)^2

theorem metric (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < w a b c ∧ 0 < w a b c*w b a c - z a b ^ 2 ∧
    w a b c*B a b c + z a b*D a b c = z a b*A a b c + w b a c*C a b c := by
  refine ⟨by unfold w; positivity,?_,?_⟩
  · have e : w a b c*w b a c - z a b ^ 2 = (a*b*c)^2*(a^2+b^2+c^2) := by
      unfold w z
      ring
    rw [e]
    positivity
  · unfold w z A B C D
    field_simp
    ring

theorem square_split (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    w a b c ^ 2 * (h a b c ^ 2 - 4*t a b c) =
    (w a b c*(A a b c-D a b c)+2*z a b*C a b c)^2 +
      4*(w a b c*w b a c-z a b^2)*C a b c^2 := by
  obtain ⟨_,_,he⟩ := metric ha hb hc
  obtain ⟨ht,hd⟩ := invariants ha hb hc
  rw [← ht,← hd]
  linear_combination 4*w a b c*C a b c*he

theorem nonnegative (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ h a b c ^ 2 - 4*t a b c := by
  obtain ⟨hw,hm,_⟩ := metric ha hb hc
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hw)
  rw [square_split ha hb hc]
  positivity

theorem repeated (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    h a b c ^ 2 - 4*t a b c = 0 ↔ a=b ∧ b=c := by
  constructor
  · intro hh
    have he := square_split ha hb hc
    rw [hh,mul_zero] at he
    obtain ⟨hw,hm,hb'⟩ := metric ha hb hc
    have hC : C a b c = 0 := by
      by_contra ne
      have hy : 0 < 4*(w a b c*w b a c-z a b^2)*C a b c^2 := by positivity
      linarith only [he,hy,sq_nonneg (w a b c*(A a b c-D a b c)+2*z a b*C a b c)]
    rw [hC] at he hb'
    have hAD : A a b c = D a b c := by
      simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp he.symm)).resolve_left hw.ne')
    have hB : B a b c = 0 := by
      rw [hAD,mul_zero,add_zero] at hb'
      exact (mul_eq_zero.mp (add_eq_right.mp hb')).resolve_left hw.ne'
    unfold B at hB
    unfold C at hC
    field_simp at hB hC
    rw [mul_zero] at hB hC
    have hac := sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hb.ne')
    have hbc := sub_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left ha.ne')
    exact ⟨hac.trans hbc.symm,hbc⟩
  · rintro ⟨rfl,rfl⟩
    unfold h t
    field_simp
    ring

theorem roots (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (g d x : ℝ) :
    let S := Real.sqrt (h a b c ^ 2 - 4*t a b c)
    x^2-d*(2-g*h a b c)*x+d^2*(1-g*h a b c+g^2*t a b c) =
    (x-d*(1-g*(h a b c+S)/2))*(x-d*(1-g*(h a b c-S)/2)) := by
  dsimp only
  linear_combination (d*g)^2/4 * Real.sq_sqrt (nonnegative ha hb hc)

theorem unbalanced :
    ¬ Balanced (entry (1/10) (1/10) 1 2 3) (entry (1/10) (1/10) 2 3 1)
      (entry (1/10) (1/10) 3 1 2) (entry (1/10) (1/10) 2 1 3)
      (entry (1/10) (1/10) 3 2 1) (entry (1/10) (1/10) 1 3 2) := by
  rw [triad _ _ _ _ _ (by norm_num [entry]) (by norm_num [entry])
    (by norm_num [entry]) (by norm_num [entry])]
  norm_num [obstruction,entry]

end TriOctagon.Balance
