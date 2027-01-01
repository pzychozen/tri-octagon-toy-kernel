import Deform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two faces are observed in their own planes and only their optimal
origins are superposed in space. The second plane is hinged on the real axis. -/
noncomputable section
namespace TriOctagon.MirrorFold
open Readouts VesicaOrigins VesicaDeform Native309
open scoped ComplexConjugate

abbrev Point := ℝ × ℝ × ℝ
def dot (a b : Point) := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2
def dist2 (a b : Point) := dot (a-b) (a-b)
def front (z : ℂ) : Point := (z.re,z.im,0)
def back (c s : ℝ) (z : ℂ) : Point := (z.re,c*z.im,-s*z.im)
def a (w : ℂ) := front w
def b (w : ℂ) (c s : ℝ) := back c s (conj w)

def observed (w : ℂ) (c s : ℝ) (p : Point) : Prop :=
  (∃ o, optimal (deform w) o ∧ p = front o) ∨
  (∃ o, optimal (mirror (deform w)) o ∧ p = back c s o)

theorem reflected (w o : ℂ) :
    optimal (mirror (deform w)) o ↔ o = conj w ∨ o = -(conj w) := by
  have v : view (mirror (deform w)) o = mirror (view (deform w) (conj o)) := by
    funext i; simp [view,mirror]
  have j (z : Triad) : areaMean (mirror z) = areaMean z := by
    rw [areaMean,areaMean,(mirror_squared z).2.2.1]
    simp [chiralSq,cA,cB,cC,mirror,area_conj]
  have h : optimal (mirror (deform w)) o ↔ optimal (deform w) (conj o) := by
    rw [optimal,v,j,(mirror_squared _).2.2.1]
    rfl
  rw [h,optimal_iff,sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h'|h')
  · left; simpa using congrArg (fun t : ℂ => conj t) h'
  · right; simpa using congrArg (fun t : ℂ => conj t) h'
  · left; simp [h']
  · right; simp [h']

theorem origins (w : ℂ) (c s : ℝ) (p : Point) :
    observed w c s p ↔ p = a w ∨ p = b w c s ∨ p = -a w ∨ p = -b w c s := by
  have f : front (-w) = -a w := by simp [a,front]
  have d : back c s (-conj w) = -b w c s := by simp [b,back]
  unfold observed
  simp only [optimal_iff,sq_eq_sq_iff_eq_or_eq_neg,reflected,or_and_right,exists_or,
    exists_eq_left,f,d]
  unfold a b
  tauto

theorem isometry (c s : ℝ) (h : c^2+s^2=1) (u v : ℂ) :
    dist2 (back c s u) (back c s v) = Complex.normSq (u-v) := by
  simp [dist2,dot,back,Complex.normSq_apply]
  linear_combination (u.im-v.im)^2*h

theorem dot_formula (w : ℂ) (c s : ℝ) :
    dot (a w) (b w c s) = w.re^2 - c*w.im^2 := by
  simp [dot,a,b,front,back]
  ring

theorem normal (w : ℂ) (c s : ℝ) (h : c^2+s^2=1) :
    dot (a w) (a w) = Complex.normSq w ∧ dot (b w c s) (b w c s) = Complex.normSq w := by
  simp [dot,a,b,front,back,Complex.normSq_apply]
  linear_combination w.im^2*h

theorem rectangle (w : ℂ) (c s : ℝ) (h : c^2+s^2=1) :
    dot (a w - b w c s) (a w - -b w c s) = 0 := by
  simp [dot,a,b,front,back]
  linear_combination -w.im^2*h

def near (w : ℂ) (c s : ℝ) := dist2 (a w) (b w c s)
def far (w : ℂ) (c s : ℝ) := dist2 (a w) (-b w c s)
def gap (w : ℂ) (c s : ℝ) := min (near w c s) (far w c s)

theorem sides (w : ℂ) (c s : ℝ) (h : c^2+s^2=1) :
    near w c s = 2*(1+c)*w.im^2 ∧
    far w c s = 4*w.re^2 + 2*(1-c)*w.im^2 := by
  simp [near,far,dist2,dot,a,b,front,back]
  constructor <;> linear_combination w.im^2*h

theorem equal_sides (w : ℂ) (c s : ℝ) (h : c^2+s^2=1) :
    near w c s = far w c s ↔ w.re^2 = c*w.im^2 := by
  rw [(sides w c s h).1,(sides w c s h).2]
  constructor <;> intro e <;> linarith only [e]

theorem dist_zero (x y : Point) : dist2 x y = 0 ↔ x = y := by
  simp only [dist2,dot,Prod.fst_sub,Prod.snd_sub,← sq]
  rw [Prod.ext_iff, Prod.ext_iff (x := x.2)]
  constructor
  · intro h
    have h₁ := sq_nonneg (x.1-y.1)
    have h₂ := sq_nonneg (x.2.1-y.2.1)
    have h₃ := sq_nonneg (x.2.2-y.2.2)
    refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith
  · rintro ⟨u,v,t⟩; simp [u,v,t]

theorem no_merger {w : ℂ} {c s : ℝ} (h : c^2+s^2=1) (lo : -1 < c)
    (hi : c < 1) (hw : w.im ≠ 0) : 0 < gap w c s := by
  rw [gap,lt_min_iff,(sides w c s h).1,(sides w c s h).2]
  have hc : 0 < 1+c := by linarith
  have hd : 0 < 1-c := by linarith
  constructor <;> positivity

theorem four {w : ℂ} {c s : ℝ} (h : c^2+s^2=1) (lo : -1 < c)
    (hi : c < 1) (hw : w.im ≠ 0) :
    {p | observed w c s p}.ncard = 4 := by
  have m := lt_min_iff.mp (no_merger h lo hi hw)
  have x : a w ≠ b w c s := fun t => m.1.ne' ((dist_zero _ _).mpr t)
  have y : a w ≠ -b w c s := fun t => m.2.ne' ((dist_zero _ _).mpr t)
  have z : b w c s ≠ -a w := fun t => y (by rw [t,neg_neg])
  have nz : 0 < Complex.normSq w := by
    rw [Complex.normSq_apply,←sq,←sq]
    positivity
  have u (v : Point) (e : dot v v = Complex.normSq w) : v ≠ -v := by
    intro eq
    have t : dot v v = -dot v v := by
      conv_lhs => lhs; rw [eq]
      simp [dot]; ring
    linarith
  have p := u _ (normal w c s h).1
  have q := u _ (normal w c s h).2
  have eq : {p | observed w c s p} = {a w, b w c s, -a w, -b w c s} := by
    ext r; simp [origins]
  rw [eq,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem,Set.ncard_singleton] <;> simp [x,y,z,p,q]

/-- Normalize by squared distance to the invariant hinge line. -/
def guaranteed (c s r : ℝ) : Prop := ∀ w : ℂ, 2*w.im^2*r ≤ gap w c s

theorem guarantee (c s : ℝ) (h : c^2+s^2=1) (r : ℝ) :
    guaranteed c s r ↔ r ≤ min (1+c) (1-c) := by
  constructor
  · intro g
    have t := g Complex.I
    rw [gap,(sides _ _ _ h).1,(sides _ _ _ h).2] at t
    norm_num [le_min_iff] at t
    rw [le_min_iff]
    constructor <;> linarith
  · intro q w
    rw [le_min_iff] at q
    rw [gap,le_min_iff,(sides _ _ _ h).1,(sides _ _ _ h).2]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right q.1 (sq_nonneg w.im)]
    · nlinarith only [mul_le_mul_of_nonneg_right q.2 (sq_nonneg w.im),sq_nonneg w.re]

theorem best_fold (c s : ℝ) (h : c^2+s^2=1) :
    guaranteed c s 1 ↔ c = 0 := by
  rw [guarantee c s h,le_min_iff]
  constructor
  · intro hh; linarith
  · rintro rfl; norm_num

theorem right_angle (φ : ℝ) (hφ : φ ∈ Set.Icc (0:ℝ) Real.pi) :
    guaranteed (Real.cos φ) (Real.sin φ) 1 ↔ φ = Real.pi / 2 := by
  rw [best_fold _ _ (Real.cos_sq_add_sin_sq φ)]
  constructor
  · intro h
    exact Real.strictAntiOn_cos.injOn hφ
      ⟨by positivity, by linarith only [Real.pi_pos]⟩ (h.trans Real.cos_pi_div_two.symm)
  · rintro rfl; exact Real.cos_pi_div_two

theorem raw_obstruction (c s : ℝ) (h : c^2+s^2=1) : gap 1 c s = 0 := by
  rw [gap,(sides _ _ _ h).1,(sides _ _ _ h).2]
  norm_num

/-- Every displayed rectangle has squared area given by the product of
the two squared chord lengths. -/
def area2 (w : ℂ) (c s : ℝ) := near w c s * far w c s

def sample (c r : ℝ) := 4*(1-(1-(1+c)*r)^2)

theorem sample_eq (w : ℂ) (hw : w.re^2+w.im^2=1) (c s : ℝ) (h : c^2+s^2=1) :
    area2 w c s = sample c (w.im^2) := by
  rw [area2,(sides _ _ _ h).1,(sides _ _ _ h).2]
  unfold sample
  linear_combination 8*(1+c)*w.im^2*hw

/-- Four rotations spaced by 45 degrees, representing eight antipodal vertices. -/
def oct (x y c : ℝ) :=
  (sample c (y^2) + sample c ((x+y)^2/2) +
   sample c (x^2) + sample c ((x-y)^2/2)) / 4

theorem oct_formula (x y c : ℝ) (h : x^2+y^2=1) :
    oct x y c = 8/3 - 3/2*(c-1/3)^2 := by
  unfold oct sample
  linear_combination (4*(1+c) - 3/2*(1+c)^2*(x^2+y^2+1))*h

theorem oct_max (x y c : ℝ) (h : x^2+y^2=1) :
    oct x y c ≤ 8/3 ∧ (oct x y c = 8/3 ↔ c = 1/3) := by
  rw [oct_formula x y c h]
  constructor
  · linarith only [sq_nonneg (c-1/3)]
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linarith
  · rintro rfl
    norm_num

theorem oct_realized :
    (1/3:ℝ)^2 + (2*Real.sqrt 2/3)^2 = 1 ∧ ¬guaranteed (1/3) (2*Real.sqrt 2/3) 1 := by
  have hh : (1/3:ℝ)^2 + (2*Real.sqrt 2/3)^2 = 1 := by
    linear_combination 4/9*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  rw [best_fold _ _ hh]
  exact ⟨hh, by norm_num⟩

#print axioms four
#print axioms right_angle
#print axioms oct_max

/-- One octagon step, repeated four times to sample all diameters. -/
def eighth (w : ℂ) : ℂ :=
  ⟨(w.re-w.im)*Real.sqrt 2/2,(w.re+w.im)*Real.sqrt 2/2⟩

theorem eighth_unit (w : ℂ) (h : w.re^2+w.im^2=1) :
    (eighth w).re^2+(eighth w).im^2=1 := by
  simp only [eighth,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [h]

theorem quarter (w : ℂ) : eighth (eighth w) = ⟨-w.im,w.re⟩ := by
  apply Complex.ext <;> simp only [eighth]
  · linear_combination -w.im/2*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
  · linear_combination w.re/2*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))

theorem octagon_average (w : ℂ) (hw : w.re^2+w.im^2=1) (c s : ℝ)
    (h : c^2+s^2=1) :
    (area2 w c s + area2 (eighth w) c s + area2 (eighth (eighth w)) c s +
     area2 (eighth (eighth (eighth w))) c s) / 4 =
     8/3 - 3/2*(c-1/3)^2 := by
  have g := eighth_unit w hw
  have k := eighth_unit _ g
  have m := eighth_unit _ k
  rw [sample_eq _ hw _ _ h,sample_eq _ g _ _ h,sample_eq _ k _ _ h,sample_eq _ m _ _ h,
    quarter w, ← oct_formula _ _ _ hw]
  have a (x : ℝ) : (x*Real.sqrt 2/2)^2 = x^2/2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  simp only [eighth,a,oct,show -w.im+w.re=w.re-w.im by ring]

theorem collision_on_hinge (w : ℂ) (h : w.im = 0) (c s : ℝ) :
    a w = b w c s := by simp [a,b,front,back,h]

theorem flat_middle : a Complex.I = -b Complex.I 1 0 := by
  simp [a,b,front,back]

theorem right_middle :
    near Complex.I 0 1 = 2 ∧ far Complex.I 0 1 = 2 ∧
    {p | observed Complex.I 0 1 p}.ncard = 4 := by
  refine ⟨?_,?_,four (by norm_num) (by norm_num) (by norm_num) (by simp)⟩
  · norm_num [(sides Complex.I 0 1 (by norm_num)).1]
  · norm_num [(sides Complex.I 0 1 (by norm_num)).2]

#print axioms octagon_average
#print axioms right_middle

/-- Orthogonal projection along the hinge, keeping the last two coordinates.
The determinant of the projected edge vectors is signed area. -/
def endDet (P Q : Point) : ℝ := P.2.1*Q.2.2 - P.2.2*Q.2.1

def endArea (w : ℂ) (c s : ℝ) :=
  |endDet (a w - b w c s) (a w - -b w c s)|

theorem end_formula (w : ℂ) (c s : ℝ) : endArea w c s = 2*w.im^2*|s| := by
  have h : endDet (a w - b w c s) (a w - -b w c s) = 2*w.im^2*s := by
    simp [endDet,a,b,front,back]
    ring
  rw [endArea,h,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*w.im^2)]

theorem end_best (w : ℂ) (hw : w.im ≠ 0) (c s : ℝ) (h : c^2+s^2=1) :
    endArea w c s ≤ 2*w.im^2 ∧ (endArea w c s = 2*w.im^2 ↔ c = 0) := by
  rw [end_formula]
  have hp : 0 < 2*w.im^2 := by positivity
  have r : |s|^2 = 1 - c^2 := by rw [sq_abs]; linarith
  constructor
  · apply mul_le_of_le_one_right hp.le
    nlinarith only [r,sq_nonneg c,abs_nonneg s]
  constructor
  · intro e
    have k : |s| = 1 := mul_left_cancel₀ hp.ne' (e.trans (mul_one _).symm)
    rw [k] at r
    apply sq_eq_zero_iff.mp
    linarith
  · rintro rfl
    have k : |s| = 1 := by nlinarith only [r,abs_nonneg s]
    rw [k,mul_one]

theorem end_unique (w : ℂ) (hw : w.im ≠ 0) (φ : ℝ) (hφ : φ ∈ Set.Icc (0:ℝ) Real.pi) :
    endArea w (Real.cos φ) (Real.sin φ) = 2*w.im^2 ↔ φ = Real.pi/2 := by
  rw [(end_best w hw _ _ (Real.cos_sq_add_sin_sq φ)).2,
    ← best_fold _ _ (Real.cos_sq_add_sin_sq φ), right_angle φ hφ]

#print axioms end_unique

end TriOctagon.MirrorFold
