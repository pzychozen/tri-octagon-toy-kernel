module

public import TriOctagon.Native
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

/-! SRG multiplication, PH03. The dimensional dictionary is an assumption. -/
@[expose] public section
noncomputable section
namespace TriOctagon.MassShell

def Pair (q : ℝ) := {u : ℝ × ℝ // 0 < u.1 ∧ 0 < u.2 ∧ u.1*u.2 = q}
def Future (q : ℝ) := {u : ℝ × ℝ // 0 < u.1 ∧ u.1^2-u.2^2 = q}

variable {q K c : ℝ}

theorem invariant (a b : ℝ) : ((a+b)/2)^2 - ((a-b)/2)^2 = a*b := by ring

theorem strict {R X : ℝ} (hq : 0 < q) (hr : 0 < R) (hs : R^2-X^2 = q) :
    |X| < R := by
  rw [abs_lt]
  constructor <;> nlinarith

def splitPair (hq : 0 < q) : Pair q ≃ Future q where
  toFun u := ⟨((u.val.1+u.val.2)/2,(u.val.1-u.val.2)/2),
    by dsimp; exact half_pos (add_pos u.property.1 u.property.2.1),
    (invariant _ _).trans u.property.2.2⟩
  invFun v := by
    have h := abs_lt.mp (strict hq v.property.1 v.property.2)
    exact ⟨(v.val.1+v.val.2,v.val.1-v.val.2),by dsimp; linarith,
      by dsimp; linarith,by dsimp; nlinarith [v.property.2]⟩
  left_inv u := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring
  right_inv v := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> ring

theorem split_bijection (hq : 0 < q) : Function.Bijective (splitPair hq) :=
  (splitPair hq).bijective

abbrev Four := ℝ × ℝ × ℝ × ℝ
def Pos (x : Four) := 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2.1 ∧ 0 < x.2.2.2
def group (x : Four) := (x.1*x.2.1*x.2.2.1,x.2.2.2)
def lift (s t u : ℝ) (x : Four) : Four :=
  (Real.exp s*x.1,Real.exp t*x.2.1,Real.exp u*x.2.2.1,Real.exp (-(s+t+u))*x.2.2.2)

theorem action (s t u : ℝ) (x : Four) :
    group (lift s t u x) =
    (Real.exp (s+t+u)*(group x).1,Real.exp (-(s+t+u))*(group x).2) := by
  simp only [lift,group,Real.exp_add]
  apply Prod.ext <;> dsimp
  ring

theorem acts_additively (s t u a b d : ℝ) (x : Four) :
    lift s t u (lift a b d x) = lift (s+a) (t+b) (u+d) x := by
  have e : -(s+a+(t+b)+(u+d)) = -(s+t+u)+ -(a+b+d) := by ring
  simp only [lift,e,Real.exp_add,mul_assoc]

theorem onto : Function.Surjective (fun p : ℝ × ℝ × ℝ => p.1 + p.2.1 + p.2.2) :=
  fun t => ⟨(t,0,0),by simp⟩

theorem invisible {x : Four} (hx : Pos x) (s t u : ℝ) :
    group (lift s t u x) = group x ↔ u = -s-t := by
  rw [action]
  constructor
  · intro h
    have hv : Real.exp (-(s+t+u)) * x.2.2.2 = 1 * x.2.2.2 := by
      simpa [group] using congrArg Prod.snd h
    have hh := Real.exp_injective ((mul_right_cancel₀ hx.2.2.2.ne' hv).trans Real.exp_zero.symm)
    linarith
  · rintro rfl
    simp [show s+t+(-s-t) = 0 by ring]

theorem fibres {x y : Four} (hx : Pos x) (hy : Pos y) :
    group y = group x ↔ ∃! p : ℝ × ℝ, lift p.1 p.2 (-p.1-p.2) x = y := by
  constructor
  · intro he
    let s := Real.log (y.1/x.1)
    let t := Real.log (y.2.1/x.2.1)
    have h₁ : Real.exp s*x.1 = y.1 := by
      unfold s
      rw [Real.exp_log (div_pos hy.1 hx.1),div_mul_cancel₀ _ hx.1.ne']
    have h₂ : Real.exp t*x.2.1 = y.2.1 := by
      unfold t
      rw [Real.exp_log (div_pos hy.2.1 hx.2.1),div_mul_cancel₀ _ hx.2.1.ne']
    refine ⟨(s,t),?_,?_⟩
    · have hg := ((invisible hx s t (-s-t)).mpr rfl).trans he.symm
      have h₃ := congrArg Prod.fst hg
      have h₄ := congrArg Prod.snd hg
      simp only [group,lift,h₁,h₂] at h₃ h₄ ⊢
      rw [h₄,mul_left_cancel₀ (mul_pos hy.1 hy.2.1).ne' h₃]
    · rintro ⟨a,b⟩ hab
      apply Prod.ext
      · exact Real.exp_injective (mul_right_cancel₀ hx.1.ne'
          ((congrArg Prod.fst hab).trans h₁.symm))
      · exact Real.exp_injective (mul_right_cancel₀ hx.2.1.ne'
          ((congrArg (fun p : Four => p.2.1) hab).trans h₂.symm))
  · rintro ⟨⟨s,t⟩,rfl,_⟩
    exact (invisible hx s t _).mpr rfl

def mass (q K c : ℝ) := K * Real.sqrt q / c^2
def Shell (m c : ℝ) := {u : ℝ × ℝ // 0 < u.1 ∧ u.1^2-c^2*u.2^2 = m^2*c^4}

theorem mass_identity (hq : 0 < q) (hc : 0 < c) (K : ℝ) :
    mass q K c ^ 2 * c^4 = K^2*q := by
  unfold mass
  field_simp
  rw [Real.sq_sqrt hq.le]

def dimensions (hq : 0 < q) (hk : 0 < K) (hc : 0 < c) :
    Future q ≃ Shell (mass q K c) c where
  toFun v := ⟨(K*v.val.1,K*v.val.2/c),mul_pos hk v.property.1,by
    dsimp
    rw [mass_identity hq hc]
    field_simp
    exact v.property.2⟩
  invFun u := ⟨(u.val.1/K,c*u.val.2/K),div_pos u.property.1 hk,by
    have he := u.property.2.trans (mass_identity hq hc K)
    dsimp
    field_simp
    nlinarith⟩
  left_inv v := by apply Subtype.ext; apply Prod.ext <;> dsimp <;> field_simp
  right_inv u := by
    refine Subtype.ext (a2 := u) ?_
    apply Prod.ext <;> dsimp <;> field_simp

theorem correspondence (hq : 0 < q) (hk : 0 < K) (hc : 0 < c) :
    0 < mass q K c ∧ Function.Bijective ((splitPair hq).trans (dimensions hq hk hc)) :=
  ⟨by unfold mass; positivity,Equiv.bijective _⟩

theorem boost (a b t K : ℝ) (hc : 0 < c) :
    let E := K*((a+b)/2)
    let p := K*((a-b)/2)/c
    let u := Real.exp t*a
    let v := Real.exp (-t)*b
    K*((u+v)/2) = Real.cosh t*E+c*Real.sinh t*p ∧
    K*((u-v)/2)/c = Real.sinh t/c*E+Real.cosh t*p := by
  simp only [Real.cosh_eq,Real.sinh_eq]
  constructor <;> field_simp <;> ring

end TriOctagon.MassShell
