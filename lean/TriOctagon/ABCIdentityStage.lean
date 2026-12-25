module

public import TriOctagon.ABCIdentityBase
public import TriOctagon.ABCTail

/-! Evaluation laws for the divided operations and their two prestages. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD
open M2Series (mode companion)
open Eval (Pair)

def atZero (r : Pair ℝ) : U := fun i => (r i).c
def atStep (τ : ℝ) (r : Pair ℝ) : U := fun i => full τ (r i)

variable {τ a : ℝ} {u : U}

theorem plus_full (τ : ℝ) (x y : DD ℝ) : full τ (plus x y) = full τ x + full τ y := by
  simp only [full,plus]
  ring

theorem sub_full (τ : ℝ) (x y : DD ℝ) : full τ (sub x y) = full τ x - full τ y := by
  simp only [full,sub]
  ring

theorem mul_full (τ : ℝ) (x y : DD ℝ) : full τ (mul τ x y) = full τ x * full τ y := by
  simp only [full,mul]
  ring

theorem scale_full (τ z : ℝ) (x : DD ℝ) : full τ (DD.scale z x) = z * full τ x := by
  simp only [full,DD.scale]
  ring

theorem T_full (τ : ℝ) : full τ (Eval.T ℝ) = τ := by simp [Eval.T,full]

theorem div_full (x y : DD ℝ) (hc : 0 < y.c) (hf : 0 < full τ y) :
    full τ (div τ x y) = full τ x / full τ y := by
  change x.c/y.c + τ*((x.d*y.c-x.c*y.d)/(y.c*full τ y)) = _
  field_simp
  unfold full
  ring

theorem root_full (x : DD ℝ) (hc : 0 < x.c) (hf : 0 ≤ full τ x) :
    full τ (root Real.sqrt τ x) = Real.sqrt (full τ x) := by
  have h : 0 < Real.sqrt x.c + Real.sqrt (full τ x) := by positivity
  change Real.sqrt x.c + τ*(x.d/(Real.sqrt x.c + Real.sqrt (full τ x))) = _
  field_simp
  have hx : full τ x = x.c+τ*x.d := rfl
  linear_combination Real.sq_sqrt hc.le - Real.sq_sqrt hf - hx

theorem mat_jr (u X : U) (i : Site) :
    Eval.dot ((params u).JR i) X = FlipJet.radialMap u X i := by
  have hv : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hv i with rfl|rfl|rfl <;>
    simp only [Eval.dot,params,Params.map,inputs,FlipJet.radialMap,FlipJet.sumR,
      show (0:Site) ≠ 1 by decide,show (0:Site) ≠ 2 by decide,show (1:Site) ≠ 0 by decide,
      show (1:Site) ≠ 2 by decide,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide,
      ↓reduceIte,val_add,val_sub,val_one,FlipJet.g_val] <;> ring

theorem mat_m (u X : U) (i : Site) :
    Eval.dot ((params u).M i) X = FlipJet.Mu u X i := by
  have hv : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases hv i with rfl|rfl|rfl <;>
    simp only [Eval.dot,params,Params.map,inputs,FlipJet.Mu,FlipJet.sumR,
      show (0:Site) ≠ 1 by decide,show (0:Site) ≠ 2 by decide,show (1:Site) ≠ 0 by decide,
      show (1:Site) ≠ 2 by decide,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide,
      ↓reduceIte,val_add,FlipJet.g_val] <;> ring

theorem p_ep (u : U) : (params u).ep = 1/20 := M2Series.coefficient_eps u
theorem p_u (u : U) : (params u).u = u := rfl
theorem p_V (u : U) (k : Bool) : (params u).V k = BranchChart.basis u k :=
  funext (FlipJet.basis_real u k)
theorem p_perp (u : U) (k : Bool) : (params u).perp k = M2Series.other u k := by
  cases k
  · exact val_neg _ _
  · rfl

theorem b_step (u : U) (τ y : ℝ) :
    atStep τ (Eval.b (params u) y) =
      (fun i => mode u i + τ * companion u y i) := by
  funext i
  change mode u i + τ*(y*val u (FlipJet.v₂ i*FlipJet.q₁ - FlipJet.v₁ i*FlipJet.q₂)) = _
  have h₁ : val u (FlipJet.v₁ i) = BranchChart.basis u false i := FlipJet.basis_real u false i
  have h₂ : val u (FlipJet.v₂ i) = BranchChart.basis u true i := FlipJet.basis_real u true i
  simp only [companion,val_sub,val_mul,h₁,h₂]
  ring

theorem pr_step (u : U) (τ : ℝ) (X : U) (B : Pair ℝ) :
    atStep τ (Eval.pr (params u) τ X B) = realStage u X (atStep τ B) τ := by
  funext i
  simp only [atStep,Eval.pr,full,realStage,mat_jr,p_u,p_ep]
  ring

theorem pi_zero (u : U) (τ : ℝ) (X : U) (B : Pair ℝ) :
    atZero (Eval.pi (params u) τ X B) = FlipJet.Mu u (atZero B) := by
  funext i
  rw [← mat_m]
  simp [atZero,Eval.pi,plus,sub,mul,DD.scale,Eval.T,Eval.dot]

theorem pi_step (u : U) (τ : ℝ) (X : U) (B : Pair ℝ) :
    atStep τ (Eval.pi (params u) τ X B) = imagStage u X (atStep τ B) τ := by
  funext i
  simp only [atStep,Eval.pi,plus_full,sub_full,mul_full,scale_full,T_full,
    imagStage, ← mat_m,Eval.dot,p_u,p_ep]
  ring

theorem den_zero (τ : ℝ) {r : DD ℝ} (h : DD ℝ) (hr : 0 < r.c) :
    (Eval.den Real.sqrt τ r h).c = r.c := by
  simp [Eval.den,root,plus,mul,Eval.T,← sq,Real.sqrt_sq hr.le]

theorem den_step (ht : 0 ≤ τ) {r : DD ℝ} (h : DD ℝ) (hr : 0 < r.c) :
    full τ (Eval.den Real.sqrt τ r h) = Real.sqrt ((full τ r)^2+τ*(full τ h)^2) := by
  rw [Eval.den,root_full]
  · simp only [plus_full,mul_full,T_full,pow_two]
  · simp only [plus,mul,Eval.T,zero_mul,add_zero]
    exact mul_pos hr hr
  · simp only [plus_full,mul_full,T_full,← sq]
    positivity

theorem radii_zero (τ : ℝ) {r : Pair ℝ} (s : Pair ℝ) (hr : ∀ i, 0 < (r i).c) :
    atZero (Eval.radii Real.sqrt τ r s) = atZero r :=
  funext fun i => den_zero τ (s i) (hr i)

theorem radii_step (ha : a^2 = τ) {r : Pair ℝ} (s : Pair ℝ) (hr : ∀ i, 0 < (r i).c) (i : Site) :
    full τ (Eval.radii Real.sqrt τ r s i) = ‖pack a (atStep τ r) (atStep τ s) i‖ := by
  rw [radius ha]
  exact den_step (by rw [← ha]; positivity) (s i) (hr i)

theorem stage_step (fx : FlipJet.Mu u u = u) {μ : ℝ} {x : Strip.V}
    (ha : a^2 = t μ x) (hn : 0 ≤ a) :
    let τ := t μ x
    let B := Eval.b (params u) (unscale x 3)
    let r := Eval.pr (params u) τ (realPart x) B
    let h := Eval.pi (params u) τ (realPart x) B
    Native.pre (1/20) (1/5) (M2Series.model u).k (BranchChart.slice u (chart u μ x)) =
      pack a (atStep τ r) (atStep τ h) := by
  dsimp only
  rw [presented,show Real.sqrt (t μ x) = a by rw [← ha, Real.sqrt_sq hn],
    prestage fx ha,pr_step,pi_step,b_step]

end TriOctagon.ABC.Identity
