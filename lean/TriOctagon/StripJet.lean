module

public import TriOctagon.BranchChart
public import TriOctagon.ZInterval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Outward-rounded simultaneous values and coordinate derivatives.
An invalid square root, reciprocal or trigonometric range disables the entire jet. -/
@[expose] public section
namespace TriOctagon.StripJet
open Boxes ZInterval Filter Topology
abbrev V := Strip.V

structure Jet where
  v : Box
  d : Fin 5 → Box
  ok : Bool

def fixed (a : Box) : Jet := ⟨a, fun _ => int 0, true⟩
def axis (a : Box) (i : Fin 5) : Jet :=
  ⟨a, fun j => if i = j then int 1 else int 0, true⟩

instance : Add Jet := ⟨fun a b =>
  ⟨plus a.v b.v, fun j => plus (a.d j) (b.d j), a.ok && b.ok⟩⟩
instance : Sub Jet := ⟨fun a b =>
  ⟨minus a.v b.v, fun j => minus (a.d j) (b.d j), a.ok && b.ok⟩⟩
instance : Mul Jet := ⟨fun a b =>
  ⟨times a.v b.v, fun j => plus (times a.v (b.d j)) (times b.v (a.d j)), a.ok && b.ok⟩⟩

def Jet.inv (a : Jet) : Jet :=
  ⟨invert a.v, fun j => times (neg (sq (invert a.v))) (a.d j), a.ok && decide (0 < a.v.lo)⟩
def Jet.sqrt (a : Jet) : Jet :=
  let t := times (int 2) (root a.v)
  ⟨root a.v, fun j => times (invert t) (a.d j),
    a.ok && decide (0 < a.v.lo) && decide (0 < t.lo)⟩
def small (v : Box) := decide (-35*S ≤ 100*v.lo ∧ 100*v.hi ≤ 35*S)
def Jet.sin (a : Jet) : Jet :=
  ⟨sine a.v, fun j => times (cosine a.v) (a.d j), a.ok && small a.v⟩
def Jet.cos (a : Jet) : Jet :=
  ⟨cosine a.v, fun j => times (neg (sine a.v)) (a.d j), a.ok && small a.v⟩

noncomputable section
def Enc (z : V) (a : Jet) (f : V → ℝ) : Prop :=
  a.ok = true → In a.v (f z) ∧ DifferentiableAt ℝ f z ∧
    ∀ j, In (a.d j) (fderiv ℝ f z (Pi.single j 1))

variable {z : V} {a b : Jet} {f g : V → ℝ}

theorem positive_of {v : Box} {x : ℝ} (hx : In v x) (h : 0 < v.lo) : 0 < x :=
  pos_of_mul_pos_left ((show (0:ℝ) < v.lo by exact_mod_cast h).trans_le hx.1) positive.le

theorem small_of {v : Box} {x : ℝ} (hx : In v x) (h : small v = true) : |x| ≤ 0.35 := by
  simp only [small,decide_eq_true_eq] at h
  have hl : (-35:ℝ)*S ≤ 100*v.lo := by exact_mod_cast h.1
  have hu : (100:ℝ)*v.hi ≤ 35*S := by exact_mod_cast h.2
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ positive).mp <;> linarith [hx.1,hx.2]

theorem constant {v : Box} {x : ℝ} (hx : In v x) : Enc z (fixed v) (fun _ => x) := by
  refine fun _ => ⟨hx,differentiableAt_const _,fun j => ?_⟩
  simp [fixed,In,int]

theorem variable_bound {v : Box} {i : Fin 5} (h : In v (z i)) :
    Enc z (axis v i) (fun y => y i) := by
  have he := hasFDerivAt_apply i z (𝕜 := ℝ)
  refine fun _ => ⟨h,he.differentiableAt,fun j => ?_⟩
  rw [he.fderiv]
  change In (if i = j then int 1 else int 0) ((Pi.single j 1 : V) i)
  rw [Pi.single_apply]
  split <;> simp [In,int]

theorem Enc.congr (hf : Enc z a f) (he : a.ok = true → g =ᶠ[𝓝 z] f) : Enc z a g := by
  intro h
  obtain ⟨hv,hd,he'⟩ := hf h
  have ht := he h
  rw [ht.eq_of_nhds,ht.fderiv_eq]
  exact ⟨hv,hd.congr_of_eventuallyEq ht,he'⟩

theorem Enc.add (hf : Enc z a f) (hg : Enc z b g) : Enc z (a+b) (fun x => f x + g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.add v,df.add dg,fun j => ?_⟩
  rw [fderiv_fun_add df dg]
  exact (p j).add (q j)

theorem Enc.sub (hf : Enc z a f) (hg : Enc z b g) : Enc z (a-b) (fun x => f x - g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.sub v,df.sub dg,fun j => ?_⟩
  rw [fderiv_fun_sub df dg]
  exact (p j).sub (q j)

theorem Enc.mul (hf : Enc z a f) (hg : Enc z b g) : Enc z (a*b) (fun x => f x * g x) := by
  intro h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (show (a.ok && b.ok) = true from h)
  obtain ⟨u,df,p⟩ := hf h₁
  obtain ⟨v,dg,q⟩ := hg h₂
  refine ⟨u.mul v,df.mul dg,fun j => ?_⟩
  rw [fderiv_fun_mul df dg]
  exact (u.mul (q j)).add (v.mul (p j))

theorem Enc.inv (hf : Enc z a f) : Enc z a.inv (fun x => (f x)⁻¹) := by
  intro h
  simp only [Jet.inv,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨u,df,p⟩ := hf h.1
  have ht := (hasDerivAt_inv (positive_of u h.2).ne').comp_hasFDerivAt z df.hasFDerivAt
  have hu := reciprocal u h.2
  refine ⟨hu,ht.differentiableAt,fun j => ?_⟩
  rw [show fderiv ℝ (fun x => (f x)⁻¹) z = _ from ht.fderiv,← inv_pow]
  exact (negative hu.pow2).mul (p j)

theorem Enc.sqrt (hf : Enc z a f) : Enc z a.sqrt (fun x => Real.sqrt (f x)) := by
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

theorem Enc.sin (hf : Enc z a f) : Enc z a.sin (fun x => Real.sin (f x)) := by
  intro h
  simp only [Jet.sin,Bool.and_eq_true] at h
  obtain ⟨u,df,p⟩ := hf h.1
  have ht := df.hasFDerivAt.sin
  have hs := small_of u h.2
  refine ⟨sinBound u hs,ht.differentiableAt,fun j => ?_⟩
  rw [ht.fderiv]
  exact (cosBound u hs).mul (p j)

theorem Enc.cos (hf : Enc z a f) : Enc z a.cos (fun x => Real.cos (f x)) := by
  intro h
  simp only [Jet.cos,Bool.and_eq_true] at h
  obtain ⟨u,df,p⟩ := hf h.1
  have ht := df.hasFDerivAt.cos
  have hs := small_of u h.2
  refine ⟨cosBound u hs,ht.differentiableAt,fun j => ?_⟩
  rw [ht.fderiv]
  exact (negative (sinBound u hs)).mul (p j)

end
end TriOctagon.StripJet
