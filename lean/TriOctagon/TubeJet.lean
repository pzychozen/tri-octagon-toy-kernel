module

public import TriOctagon.ReturnChart
public import TriOctagon.StripJet

/-! Track interval derivatives in the two RETURN chart directions. The fast
integer square root is checked against the exact defining inequalities. -/
@[expose] public section
namespace TriOctagon.Tube
open Boxes ZInterval StripJet ReturnBox

def refineRoot (n : ℕ) : ℕ → ℕ
  | 0 => 2 * 10^30
  | i+1 => let t := refineRoot n i; (t+n/t)/2

def fastRoot (n : ℕ) : ℕ :=
  let r := refineRoot n 12
  if r^2 ≤ n ∧ n < (r+1)^2 then r else Nat.sqrt n

def quick (a : Box) : Box :=
  ⟨fastRoot (a.lo*S).toNat,(fastRoot (a.hi*S).toNat:ℤ)+1⟩
def rt (a : Jet) : Jet :=
  let t := times (int 2) (quick a.v)
  ⟨quick a.v, fun j => times (invert t) (a.d j),
    a.ok && decide (0 < a.v.lo) && decide (0 < t.lo)⟩

theorem correct (n : ℕ) : fastRoot n = Nat.sqrt n := by
  unfold fastRoot
  dsimp only
  split
  · exact (Nat.eq_sqrt').mpr (by assumption)
  · rfl

theorem rt_eq (a : Jet) : rt a = a.sqrt := by
  have hr (b : Box) : quick b = root b := by simp only [quick,correct,root,lowerRoot]
  simp only [rt,Jet.sqrt,hr]

noncomputable section
def axisDir (i : Bool) : Plane := if i then (0,1) else (1,0)
def index (i : Bool) : Fin 5 := if i then 1 else 0

def Tracks (z : Plane) (a : Jet) (f : Plane → ℝ) : Prop :=
  a.ok = true → In a.v (f z) ∧ DifferentiableAt ℝ f z ∧
    ∀ j : Bool, In (a.d (index j)) (fderiv ℝ f z (axisDir j))

variable {z : Plane} {a b : Jet} {f g : Plane → ℝ}

theorem const {v : Box} {x : ℝ} (hx : In v x) : Tracks z (fixed v) (fun _ => x) := by
  refine fun _ => ⟨hx,differentiableAt_const _,fun j => ?_⟩
  simp [fixed,In,int]

theorem first {v : Box} (h : In v z.1) : Tracks z (axis v 0) Prod.fst := by
  have h₁ : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) z := hasFDerivAt_fst
  refine fun _ => ⟨h,h₁.differentiableAt,fun j => ?_⟩
  rw [h₁.fderiv]
  cases j <;> simp [axis,axisDir,index,In,int]

theorem second {v : Box} (h : In v z.2) : Tracks z (axis v 1) Prod.snd := by
  have h₁ : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
  refine fun _ => ⟨h,h₁.differentiableAt,fun j => ?_⟩
  rw [h₁.fderiv]
  cases j <;> simp [axis,axisDir,index,In,int]

theorem Tracks.add (hf : Tracks z a f) (hg : Tracks z b g) : Tracks z (a+b) (fun x => f x + g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.add v,df.add dg,fun j => ?_⟩
  rw [fderiv_fun_add df dg]
  exact (p j).add (q j)

theorem Tracks.sub (hf : Tracks z a f) (hg : Tracks z b g) : Tracks z (a-b) (fun x => f x - g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.sub v,df.sub dg,fun j => ?_⟩
  rw [fderiv_fun_sub df dg]
  exact (p j).sub (q j)

theorem Tracks.mul (hf : Tracks z a f) (hg : Tracks z b g) : Tracks z (a*b) (fun x => f x * g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.mul v,df.mul dg,fun j => ?_⟩
  rw [fderiv_fun_mul df dg]
  exact (u.mul (q j)).add (v.mul (p j))

theorem Tracks.inv (hf : Tracks z a f) : Tracks z a.inv (fun x => (f x)⁻¹) := by
  intro h
  simp only [Jet.inv,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨u,df,p⟩ := hf h.1
  have ht := (hasDerivAt_inv (positive_of u h.2).ne').comp_hasFDerivAt z df.hasFDerivAt
  have hu := reciprocal u h.2
  refine ⟨hu,ht.differentiableAt,fun j => ?_⟩
  rw [show fderiv ℝ (fun x => (f x)⁻¹) z = _ from ht.fderiv,← inv_pow]
  exact (negative hu.pow2).mul (p j)

theorem Tracks.sqrt (hf : Tracks z a f) : Tracks z a.sqrt (fun x => Real.sqrt (f x)) := by
  intro h
  simp only [Jet.sqrt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨u,df,p⟩ := hf h.1.1
  have ht := df.hasFDerivAt.sqrt (positive_of u h.1.2).ne'
  have hu := radical u h.1.2.le
  have hh := reciprocal ((exactInt 2).mul hu) h.2
  push_cast at hh
  refine ⟨hu,ht.differentiableAt,fun j => ?_⟩
  rw [ht.fderiv,one_div]
  exact hh.mul (p j)


theorem Tracks.quick (h : Tracks z a f) : Tracks z (rt a) (fun x => Real.sqrt (f x)) := by
  rw [rt_eq]
  exact h.sqrt

end
end TriOctagon.Tube
