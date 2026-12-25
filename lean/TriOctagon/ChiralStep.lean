module

public import TriOctagon.Arc

/-! Exact finite-step change in the magnitude of Re(x) × Im(x). -/
@[expose] public section
noncomputable section
namespace TriOctagon.Central
open Native Bearings Symmetry
open scoped ComplexConjugate

def mean (u v : ℝ) := u+v/2
def postMean (u v l : ℝ) := mean u v - 3*l*Real.sin (3*mean u v)*Real.cos (3*v/2)
def postV (u v l : ℝ) := v-2*l*Real.sin (3*v/2)*(Real.cos (3*mean u v)+2*Real.cos (3*v/2))
def postU (u v l : ℝ) := postMean u v l-postV u v l/2

theorem pair_step (u v l : ℝ) :
    postU u v l = u+l*(-2*Real.sin (3*u)+Real.sin (3*v)-Real.sin (3*(u+v))) ∧
    postV u v l = v+l*(Real.sin (3*u)-Real.sin (3*(u+v))-2*Real.sin (3*v)) := by
  have h1 : Real.sin (3*u) = Real.sin (3*mean u v)*Real.cos (3*v/2) -
      Real.cos (3*mean u v)*Real.sin (3*v/2) := by
    rw [← Real.sin_sub]
    congr 1
    unfold mean
    ring
  have h2 : Real.sin (3*(u+v)) = Real.sin (3*mean u v)*Real.cos (3*v/2) +
      Real.cos (3*mean u v)*Real.sin (3*v/2) := by
    rw [← Real.sin_add]
    congr 1
    unfold mean
    ring
  have h3 : Real.sin (3*v) = 2*Real.sin (3*v/2)*Real.cos (3*v/2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  rw [h1,h2,h3]
  unfold postU postMean postV mean
  constructor <;> ring

def shifted (x : Tri) (θ : Wells 3) (l : ℝ) (i : ZMod 3) := θ i + kick l x i

theorem shifted_lift {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i)) (l : ℝ)
    (i : ZMod 3) : Lifted (sync l x i) (shifted x θ l i) := by
  rw [Lifted,shifted,rotor_add,sync,turn_norm,← mul_assoc,← show x i = _ from h i]
  rfl

theorem native_pair {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i))
    (hn : ∀ i, x i ≠ 0) (l : ℝ) :
    let u := θ 1-θ 0
    let v := θ 2-θ 1
    shifted x θ l 1 - shifted x θ l 0 = postU u v l ∧
    shifted x θ l 2 - shifted x θ l 1 = postV u v l := by
  dsimp only
  rw [(pair_step _ _ _).1,(pair_step _ _ _).2]
  simp only [shifted,kick,show (0 : ZMod 3)-1 = 2 by decide,
    show (1 : ZMod 3)+1 = 2 by decide,show (2 : ZMod 3)-1 = 1 by decide,
    show (2 : ZMod 3)+1 = 0 by decide,zero_add,sub_self]
  rw [pair_swap (x 0) (x 1),pair_swap (x 0) (x 2),pair_swap (x 1) (x 2),
    pair_lifted (h 0) (h 1) (hn _) (hn _),pair_lifted (h 0) (h 2) (hn _) (hn _),
    pair_lifted (h 1) (h 2) (hn _) (hn _),
    show θ 1-θ 0+(θ 2-θ 1) = θ 2-θ 0 by ring]
  constructor <;> ring

def area (x : Tri) (i j : ZMod 3) := (x i).re*(x j).im-(x i).im*(x j).re
def chiSq (x : Tri) := area x 1 2 ^ 2 + area x 2 0 ^ 2 + area x 0 1 ^ 2
def magnitude (x : Tri) := Real.sqrt (chiSq x)

def diff (s t : ℝ) := Real.sin t ^ 2 - Real.sin s ^ 2
def weighted (r s t u v l : ℝ) :=
  (r*s)^2*diff u (postU u v l) + (s*t)^2*diff v (postV u v l) +
  (r*t)^2*diff (u+v) (postU u v l+postV u v l)

theorem chiral_formula {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i)) :
    chiSq x = (‖x 0‖*‖x 1‖)^2*Real.sin (θ 1-θ 0)^2 +
      (‖x 1‖*‖x 2‖)^2*Real.sin (θ 2-θ 1)^2 +
      (‖x 0‖*‖x 2‖)^2*Real.sin ((θ 1-θ 0)+(θ 2-θ 1))^2 := by
  have he (i j : ZMod 3) :
      area x i j = ‖x i‖*‖x j‖*Real.sin (θ j-θ i) := by
    have hi := congrArg Complex.im (lifted_product (h i) (h j))
    rw [Complex.mul_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
      Complex.conj_im,(rotor_coord _).2] at hi
    unfold area
    linarith
  rw [chiSq,he,he,he,show θ 0-θ 2 = -((θ 1-θ 0)+(θ 2-θ 1)) by ring,Real.sin_neg]
  ring

theorem finite_step {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i))
    (hn : ∀ i, x i ≠ 0) (l : ℝ) :
    chiSq (sync l x) - chiSq x =
      weighted ‖x 0‖ ‖x 1‖ ‖x 2‖ (θ 1-θ 0) (θ 2-θ 1) l := by
  obtain ⟨hu,hv⟩ := native_pair h hn l
  have hs (i : ZMod 3) : ‖sync l x i‖ = ‖x i‖ := turn_norm _ _
  rw [chiral_formula (shifted_lift h l),chiral_formula h,hu,hv,hs,hs,hs]
  unfold weighted diff
  ring

theorem magnitude_criterion {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i))
    (hn : ∀ i, x i ≠ 0) (l : ℝ) :
    let d := weighted ‖x 0‖ ‖x 1‖ ‖x 2‖ (θ 1-θ 0) (θ 2-θ 1) l
    (0 < d ↔ magnitude x < magnitude (sync l x)) ∧
    (d = 0 ↔ magnitude (sync l x) = magnitude x) ∧
    (d < 0 ↔ magnitude (sync l x) < magnitude x) := by
  have he (y : Tri) : magnitude y ^ 2 = chiSq y :=
    Real.sq_sqrt (by unfold chiSq; positivity)
  have hp (y : Tri) : 0 ≤ magnitude y := Real.sqrt_nonneg _
  dsimp only
  rw [← finite_step h hn l,← he,← he]
  have h1 := hp x
  have h2 := hp (sync l x)
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro hh <;> nlinarith

end TriOctagon.Central
