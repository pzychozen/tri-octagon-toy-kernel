module

public import TriOctagon.D1Coordinates
public import Mathlib.Analysis.Calculus.DSlope

/-! D1 (D34). The removable quotient is an analytic slope, including
at h = 0. The other six equations use the exact native update. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Native ResponseDrift Filter Topology
open scoped ComplexConjugate

abbrev Unknown := Tri × ℝ
abbrev Param := ℝ × Vec
def w (y : Unknown) : Tri := 1+y.1
def remExp (t : ℝ) : ℂ := 1 - Complex.exp (-(t:ℂ)*Complex.I)
def E (h t : ℝ) : ℂ := (t:ℂ) * dslope remExp 0 (h*t)

@[fun_prop] theorem coe_contDiff : ContDiff ℝ ⊤ Complex.ofReal := Complex.ofRealCLM.contDiff
@[fun_prop] theorem re_contDiff : ContDiff ℝ ⊤ Complex.re := Complex.reCLM.contDiff
@[fun_prop] theorem im_contDiff : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff

theorem remExp_diff : ContDiff ℝ ⊤ remExp := by
  unfold remExp
  fun_prop

theorem remExp_deriv : HasDerivAt remExp Complex.I 0 := by
  have hu := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.neg.mul_const Complex.I).cexp).const_sub 1
  unfold remExp
  simpa using hu

theorem E_analytic (h t : ℝ) : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => E p.1 p.2) (h,t) := by
  have hf : ContDiffAt ℝ ⊤ (dslope remExp 0) (h*t) :=
    ((remExp_diff.contDiffAt (x := h*t)).analyticAt.dslope 0).contDiffAt
  refine ContDiffAt.mul (by fun_prop) (hf.comp (h,t) (f := fun p => p.1*p.2) ?_)
  fun_prop

@[simp] theorem E_zero (t : ℝ) : E 0 t = t*Complex.I := by
  rw [E,zero_mul,dslope_same,remExp_deriv.deriv]

@[simp] theorem E_tzero (h : ℝ) : E h 0 = 0 := by simp [E]

theorem E_mul (h t : ℝ) : (h:ℂ)*E h t = 1-factor (-(h*t)) := by
  have he := sub_smul_dslope remExp 0 (h*t)
  rw [sub_zero,Complex.real_smul,Complex.ofReal_mul,remExp,remExp] at he
  rw [E,← mul_assoc,he]
  simp [factor]

def residual (p : Param) (y : Unknown) : Unknown :=
  (fun i => amp p.2 (w y) i + w y i *
    E p.1 (dose (stage p.1 p.2 (w y)) i - y.2),
    (∑ i, (y.1 i).im)/3)

@[simp] theorem w_zero : w 0 = 1 := by simp [w]
@[simp] theorem solution_zero (h : ℝ) : residual (h,0) 0 = 0 := by
  ext i <;> simp [residual]

def good (p : Param) (y : Unknown) : Prop := (∀ i, 0 < (w y i).re) ∧
  (∀ i, stage p.1 p.2 (w y) i ≠ 0) ∧ |p.1*y.2| < Real.pi

theorem prestage_ne {p : Param} {y : Unknown} (hg : good p y) (i : Site) :
    pre p.1 (p.1/6) (1+p.2) (embed (w y)) i ≠ 0 := by
  rw [prestage]
  exact mul_ne_zero (ref_ne _) (hg.2.1 _)

theorem state_ne {p : Param} {y : Unknown} (hg : good p y) (i : Site) :
    embed (w y) i ≠ 0 := by
  apply mul_ne_zero (ref_ne _)
  intro he
  have hh := hg.1 i
  simp [he] at hh

theorem factor_plus (u v : ℝ) : factor u * factor v = factor (u+v) := by
  simp only [factor,← Complex.exp_add,Complex.ofReal_add,add_mul]

theorem divided {p : Param} {y : Unknown} (hr : residual p y = 0) (i : Site) :
    stage p.1 p.2 (w y) i =
      w y i * factor (-(p.1*(dose (stage p.1 p.2 (w y)) i-y.2))) := by
  have hs := congrFun (congrArg Prod.fst hr) i
  simp only [residual,Prod.fst_zero,Pi.zero_apply] at hs
  have he := E_mul p.1 (dose (stage p.1 p.2 (w y)) i-y.2)
  rw [stage]
  linear_combination (p.1:ℂ)*hs - w y i*he

theorem native {p : Param} {y : Unknown} (hg : good p y) (hr : residual p y = 0) :
    relative p.1 p.2 (embed (w y)) (p.1*y.2) := by
  unfold relative F step
  rw [prestage]
  funext i
  rw [sync,kick_embed _ hg.2.1]
  change (ref i * stage p.1 p.2 (w y) i) * factor _ = factor _ * (ref i * w y i)
  rw [divided hr,← mul_assoc,mul_assoc,factor_plus,
    show -(p.1*(dose (stage p.1 p.2 (w y)) i-y.2)) + p.1*dose (stage p.1 p.2 (w y)) i =
      p.1*y.2 by ring,mul_comm]

theorem generator_root {x : Vec} {y : Unknown} (hg : good (0,x) y)
    (hr : residual (0,x) y = 0) (i : Site) :
    generatorField x (embed (w y)) i = Complex.I * (y.2:ℂ) * embed (w y) i := by
  have hs := congrFun (congrArg Prod.fst hr) i
  have hu : ∀ j, w y j ≠ 0 := by
    intro j
    have hf := hg.2.1 j
    simpa [stage] using hf
  simp only [residual,E_zero,Prod.fst_zero,Pi.zero_apply,
    show stage 0 x (w y) = w y by funext j; simp [stage]] at hs
  rw [generatorField,prestage,kick_embed 1 hu,one_mul]
  simp only [embed,stage,Complex.ofReal_one,one_mul]
  push_cast at hs
  linear_combination ref i*hs

theorem slice {p : Param} {y : Unknown} (hg : good p y) (hr : residual p y = 0) :
    (∑ i, (conj (ref i)*embed (w y) i).im) = 0 ∧
    0 < ∑ i, (conj (ref i)*embed (w y) i).re := by
  have he (i : Site) : conj (ref i)*embed (w y) i = ((1/2:ℝ):ℂ) * w y i := by
    rw [embed,← mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,ref_norm]
  have h := congrArg Prod.snd hr
  simp only [residual,Prod.snd_zero] at h
  simp only [he,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,sub_zero]
  constructor
  · simp only [w,Pi.add_apply,Pi.one_apply,Complex.add_im,Complex.one_im,zero_add,
      ← Finset.mul_sum]
    linarith
  · exact Finset.sum_pos (fun i _ => mul_pos (by norm_num) (hg.1 i)) Finset.univ_nonempty

end TriOctagon.D1
