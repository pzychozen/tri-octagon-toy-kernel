module

public import TriOctagon.TubeJet

/-! One simultaneous chart update and its interval program. We propagate
derivatives of the whole orbit, including the state dependence of the height. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes ReturnBox StripJet

abbrev State := Jet × Jet
def one := fixed (int 1)
def two := fixed (int 2)
def half := fixed (over (int 1) 2)
def p (u : State) := one + u.1 * half
def z (u : State) := rt (one-u.1*u.1) * half
def cs (u : State) := (one-u.2*u.2) * (one+u.2*u.2).inv
def sn (u : State) := two*u.2 * (one+u.2*u.2).inv
def radial (u : State) := z u*z u*sn u - p u*z u*(cs u*cs u)
def tangent (u : State) := z u*z u*cs u - p u*p u*sn u + p u*z u*sn u*cs u
def vertical (u : State) := p u*p u*(cs u*cs u)-p u*z u*sn u
def A (k : Box) (u : State) := p u + fixed k*radial u
def B (k : Box) (u : State) := fixed k*tangent u
def D (k : Box) (u : State) := z u + fixed k*vertical u
def dist2 (k : Box) (u : State) := A k u*A k u+B k u*B k u
def hyp (k : Box) (u : State) := rt (dist2 k u)
def shift (k : Box) (u : State) := B k u * (hyp k u + A k u).inv
def pole (k : Box) (u : State) := hyp k u + cs u*A k u - sn u*B k u
def next (k : Box) (u : State) : State :=
  (D k u * (rt (dist2 k u + D k u*D k u)).inv,
   (u.2 + shift k u) * (one - u.2*shift k u).inv)
def guard (k : Box) (u : State) : Bool :=
  decide (-S < u.1.v.lo ∧ u.1.v.hi < S) &&
  (pole k u).ok && decide (0 < (pole k u).v.lo) &&
  (hyp k u + A k u).ok && decide (0 < (hyp k u + A k u).v.lo) && (next k u).1.ok && (next k u).2.ok

def steps (drive : ℕ → Box) : ℕ → ℕ → State → (State → Bool) → Bool
  | 0, _, u, test => test u
  | n+1, t, u, test => guard (drive t) u && steps drive n (t+1) (next (drive t) u) test

noncomputable section
open ReturnChart
def radius (x : Plane) := 1+x.1/2
def high (x : Plane) := Real.sqrt (1-x.1^2)/2
def a (k : ℝ) (x : Plane) := radius x + k*ReturnChart.radial (radius x) (high x) x.2
def b (k : ℝ) (x : Plane) := k*ReturnChart.tangent (radius x) (high x) x.2
def d (k : ℝ) (x : Plane) := high x + k*ReturnChart.vertical (radius x) (high x) x.2
def H (k : ℝ) (x : Plane) := Real.sqrt (a k x^2+b k x^2)
def angle (k : ℝ) (x : Plane) := b k x / (H k x + a k x)
def chartStep (k : ℝ) (x : Plane) : Plane :=
  (d k x / Real.sqrt (a k x^2+b k x^2+d k x^2),
   (x.2+angle k x)/(1-x.2*angle k x))

def Good (k : ℝ) (x : Plane) :=
  |x.1| < 1 ∧ 0 < H k x + a k x ∧ 0 < H k x + C x.2*a k x - ReturnChart.S x.2*b k x

variable {u : State} {x : Plane} {k : Box} {g : ℝ} {f : Plane → Plane}
def Both (x : Plane) (u : State) (f : Plane → Plane) :=
  Tracks x u.1 (fun y => (f y).1) ∧ Tracks x u.2 (fun y => (f y).2)

theorem compute (hf : Both x u f) (hk : In k g) (hv : guard k u = true) (hc : u.1.ok = true) :
    Good g (f x) ∧ Both x (next k u) (fun y => chartStep g (f y)) := by
  have h₁ : Tracks x one (fun _ => 1) := const (by simpa using exactInt 1)
  have h₂ : Tracks x two (fun _ => 2) := const (by simpa using exactInt 2)
  have ht : Tracks x half (fun _ => 1/2) :=
    const (by simpa using (exactInt 1).div (show (0:ℤ)<2 by decide))
  have h := const (z:=x) hk
  have hr : Tracks x (p u) (fun y => radius (f y)) := by
    simpa only [p,radius,one_div,div_eq_mul_inv,one_mul] using h₁.add (hf.1.mul ht)
  have hz : Tracks x (z u) (fun y => high (f y)) := by
    simpa only [z,high,pow_two,div_eq_mul_inv,one_mul] using
      (h₁.sub (hf.1.mul hf.1)).quick.mul ht
  have hq := (h₁.add (hf.2.mul hf.2)).inv
  have hC : Tracks x (cs u) (fun y => C (f y).2) := by
    simpa only [cs,C,pow_two,div_eq_mul_inv] using (h₁.sub (hf.2.mul hf.2)).mul hq
  have hS : Tracks x (sn u) (fun y => ReturnChart.S (f y).2) := by
    simpa only [sn,ReturnChart.S,pow_two,div_eq_mul_inv] using (h₂.mul hf.2).mul hq
  have ha : Tracks x (A k u) (fun y => a g (f y)) := by
    simpa only [A,radial,a,ReturnChart.radial,pow_two] using
      hr.add (h.mul (((hz.mul hz).mul hS).sub ((hr.mul hz).mul (hC.mul hC))))
  have hb : Tracks x (B k u) (fun y => b g (f y)) := by
    simpa only [B,tangent,b,ReturnChart.tangent,pow_two] using
      h.mul ((((hz.mul hz).mul hC).sub ((hr.mul hr).mul hS)).add (((hr.mul hz).mul hS).mul hC))
  have hd : Tracks x (D k u) (fun y => d g (f y)) := by
    simpa only [D,vertical,d,ReturnChart.vertical,pow_two] using
      hz.add (h.mul (((hr.mul hr).mul (hC.mul hC)).sub ((hr.mul hz).mul hS)))
  have hw := (ha.mul ha).add (hb.mul hb)
  have hh : Tracks x (hyp k u) (fun y => H g (f y)) := by
    simpa only [hyp,dist2,H,pow_two] using hw.quick
  have hl : Tracks x (shift k u) (fun y => angle g (f y)) := by
    simpa only [shift,angle,div_eq_mul_inv] using hb.mul (hh.add ha).inv
  simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨hlo,hhi⟩,ho⟩,hp⟩,hj⟩,he⟩,_⟩,_⟩ := hv
  have hi := ((hf.1 hc).1)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [abs_lt]
    constructor <;> apply (mul_lt_mul_iff_left₀ positive).mp
    · rw [neg_mul,one_mul]
      exact (show -(Boxes.S:ℝ) < u.1.v.lo by exact_mod_cast hlo).trans_le hi.1
    · rw [one_mul]
      exact hi.2.trans_lt (by exact_mod_cast hhi)
  · exact positive_of (((hh.add ha) hj).1) he
  · exact positive_of ((((hh.add (hC.mul ha)).sub (hS.mul hb)) ho).1) hp
  · simpa only [next,chartStep,dist2,pow_two,div_eq_mul_inv] using
      hd.mul (hw.add (hd.mul hd)).quick.inv
  · simpa only [next,chartStep,div_eq_mul_inv] using
      (hf.2.add hl).mul (h₁.sub (hf.2.mul hl)).inv

end
end TriOctagon.Tube
