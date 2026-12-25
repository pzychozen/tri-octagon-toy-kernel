module

public import TriOctagon.Response
public import Mathlib.Tactic.FieldSimp

/-! NRG §5. Positive diagonal balance and the exact obstruction. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Balance

/-- Order 12, 23, 31, 21, 32, 13. -/
def Balanced (a b c d e f : ℝ) : Prop :=
  ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x*a = y*d ∧ y*b = z*e ∧ z*c = x*f

theorem cycle {a b c d e f : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d)
    (hf : 0 < f) :
    Balanced a b c d e f ↔ a*b*c = d*e*f := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,h1,h2,h3⟩
    apply mul_left_cancel₀ (show x*y*z ≠ 0 by positivity)
    calc
      _ = (x*a)*(y*b)*(z*c) := by ring
      _ = _ := by rw [h1,h2,h3]; ring
  · intro h
    refine ⟨d*c,a*c,f*d,by positivity,by positivity,by positivity,by ring,?_,by ring⟩
    linear_combination h

def entry (g l a b c : ℝ) :=
  (1-3*l)*g*b/a + l*(1-g*(a+b+c)/b+g*b*(1/a+1/b+1/c))

def obstruction (g l a b c : ℝ) :=
  entry g l a b c * entry g l b c a * entry g l c a b -
  entry g l b a c * entry g l c b a * entry g l a c b

def K (g l a b c : ℝ) :=
  g^2*l*(a+b+c)^3 + (g^2*(1-2*l)-g*l)*(a+b+c)*(a*b+a*c+b*c) + (3*g*l-g+l)*a*b*c

set_option maxHeartbeats 3000000 in
theorem factorization (g l : ℝ) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    obstruction g l a b c = g*l*(1-3*l)*(a-b)*(a-c)*(b-c)/(a^2*b^2*c^2)*K g l a b c := by
  unfold obstruction entry K
  field_simp
  ring

theorem equal_entry (g l : ℝ) {a : ℝ} (ha : 0 < a) :
    entry g l a a a = g+l-3*g*l := by
  unfold entry
  field_simp
  ring

theorem positivity_at_reference (g l : ℝ) {a : ℝ} (ha : 0 < a)
    (hs : |(1-3*g)*(1-3*l)| < 1) :
    0 < entry g l a a a ∧ entry g l a a a < 2/3 := by
  rw [equal_entry g l ha]
  obtain ⟨h1,h2⟩ := abs_lt.mp hs
  constructor <;> linarith

theorem triad (g l a b c : ℝ) (h12 : 0 < entry g l a b c)
    (h31 : 0 < entry g l c a b) (h21 : 0 < entry g l b a c)
    (h13 : 0 < entry g l a c b) :
    Balanced (entry g l a b c) (entry g l b c a) (entry g l c a b)
      (entry g l b a c) (entry g l c b a) (entry g l a c b) ↔
    obstruction g l a b c = 0 := by
  rw [cycle h12 h31 h21 h13,obstruction,sub_eq_zero]

open Filter Topology

theorem local_balance (g l : ℝ) {r : ℝ} (hr : 0 < r)
    (hs : |(1-3*g)*(1-3*l)| < 1) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (r,r,r),
    let a := p.1
    let b := p.2.1
    let c := p.2.2
    Balanced (entry g l a b c) (entry g l b c a) (entry g l c a b)
      (entry g l b a c) (entry g l c b a) (entry g l a c b) ↔
    obstruction g l a b c = 0 := by
  have pos (f : ℝ × ℝ × ℝ → ℝ) (hf : ContinuousAt f (r,r,r))
      (he : f (r,r,r) = entry g l r r r) :
      ∀ᶠ p in 𝓝 (r,r,r), 0 < f p :=
    hf.eventually (lt_mem_nhds (by rw [he]; exact (positivity_at_reference g l hr hs).1))
  have h₁ := pos (fun p => entry g l p.1 p.2.1 p.2.2) (by
    unfold entry; fun_prop (disch := simp [hr.ne'])) rfl
  have h₂ := pos (fun p => entry g l p.2.2 p.1 p.2.1) (by
    unfold entry; fun_prop (disch := simp [hr.ne'])) rfl
  have h₃ := pos (fun p => entry g l p.2.1 p.1 p.2.2) (by
    unfold entry; fun_prop (disch := simp [hr.ne'])) rfl
  have h₄ := pos (fun p => entry g l p.1 p.2.2 p.2.1) (by
    unfold entry; fun_prop (disch := simp [hr.ne'])) rfl
  filter_upwards [h₁,h₂,h₃,h₄] with p hp hq ha hb using
    triad g l p.1 p.2.1 p.2.2 hp hq ha hb

end TriOctagon.Balance
