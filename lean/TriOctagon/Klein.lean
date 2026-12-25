module

public import TriOctagon.LoopLift

/-! Three-Way I. Homogeneous pairs keep infinity and the exceptional
points of the affine charts in the polynomial identities. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Klein

abbrev Pair := ℂ × ℂ
def R (p : Pair) : Pair := (p.2,p.1)
def T (a b : ℂ) (p : Pair) : Pair := ((a+1)*p.1-b*p.2,b*p.1-(a+1)*p.2)
def Δ (a b : ℂ) := (a+1)^2-b^2
def F (a b : ℂ) (p : Pair) : Pair :=
  (a*p.1^2-b*p.1*p.2+p.2^2,p.1^2-b*p.1*p.2+a*p.2^2)
def chart (a b d : ℂ) (p : Pair) : Pair :=
  ((a+1+b)*(p.1-p.2),d*(p.1+p.2))
def neg (p : Pair) : Pair := (-p.1,p.2)
def normal (k : ℂ) (u : Pair) : Pair :=
  (u.1^2+u.2^2+k*u.1*u.2,u.1^2+u.2^2-k*u.1*u.2)
def same (p q : Pair) := p.1*q.2 = p.2*q.1

theorem involutions (a b : ℂ) (p : Pair) :
    R (R p) = p ∧ T a b (T a b p) = Δ a b • p ∧ T a b (R p) = -R (T a b p) := by
  simp [R,T,Δ,Prod.ext_iff]
  repeat' first | constructor | ring1

theorem fibres (a b : ℂ) (p : Pair) :
    F a b (R p) = R (F a b p) ∧ F a b (T a b p) = Δ a b • F a b p := by
  simp [F,T,R,Δ,Prod.ext_iff]
  repeat' first | constructor | ring1

theorem constant (b : ℂ) (p : Pair) : (F 1 b p).1 = (F 1 b p).2 := by simp [F]

variable {a b d : ℂ}

theorem coherent (hd : d^2 = Δ a b) (h : Δ a b ≠ 0) :
    d ≠ 0 ∧ a+1+b ≠ 0 ∧ a+1-b ≠ 0 ∧ (a+1+b)/d = d/(a+1-b) := by
  have he : (a+1+b)*(a+1-b) = Δ a b := by unfold Δ;ring
  have hc : (a+1+b)*(a+1-b) ≠ 0 := he ▸ h
  have hn : d ≠ 0 := by intro e; simp [e] at hd; exact h hd.symm
  refine ⟨hn,left_ne_zero_of_mul hc,right_ne_zero_of_mul hc,?_⟩
  rw [div_eq_div_iff hn (right_ne_zero_of_mul hc),he,← sq,hd]

theorem change_variables (hd : d^2 = Δ a b) (p : Pair) :
    chart a b d (R p) = neg (chart a b d p) ∧
    chart a b d (T a b p) = d • R (chart a b d p) := by
  simp only [chart,R,T,neg,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  unfold Δ at hd
  refine ⟨⟨by ring,by ring⟩,?_,by ring⟩
  linear_combination -(p.1+p.2)*hd

theorem invertible (hd : d^2 = Δ a b) (h : Δ a b ≠ 0) (p q : Pair) :
    same (chart a b d p) (chart a b d q) ↔ same p q := by
  obtain ⟨hn,hb,_⟩ := coherent hd h
  have e : (2:ℂ)*(a+1+b)*d ≠ 0 := by exact mul_ne_zero (mul_ne_zero (by norm_num) hb) hn
  simp only [same,chart]
  constructor
  · intro eq
    apply mul_left_cancel₀ e
    linear_combination eq
  · intro eq
    linear_combination (2*(a+1+b)*d)*eq

theorem normalized (hd : d^2 = Δ a b) (h : Δ a b ≠ 0) (p : Pair) :
    normal (2*(a-1)/d) (chart a b d p) = (4*(a+1+b)) • F a b p := by
  have hn := (coherent hd h).1
  simp only [normal,chart,F,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    mul_pow,hd,Δ]
  constructor <;> field_simp <;> ring

def action (s t : Bool) (p : Pair) : Pair :=
  let q := if t then R p else p
  if s then neg q else q

theorem klein_four (s t i j : Bool) (p : Pair) :
    same (action s t (action i j p)) (action (s ^^ i) (t ^^ j) p) := by
  cases s <;> cases t <;> cases i <;> cases j <;> simp [same,action,R,neg,mul_comm]

theorem four_distinct (s t i j : Bool)
    (h : same (action s t (2,1)) (action i j (2,1))) : s = i ∧ t = j := by
  cases s <;> cases t <;> cases i <;> cases j <;> norm_num [same,action,R,neg] at *

end TriOctagon.Klein
