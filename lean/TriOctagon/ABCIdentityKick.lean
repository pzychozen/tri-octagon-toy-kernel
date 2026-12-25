module

public import TriOctagon.ABCIdentityStage

/-! The cubic formula uses the two *other* sites and total radii. Its
constant part is the linear action about the positive host. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD
open Eval (Pair)

variable {τ a μ : ℝ} {u : U} {r s ρ : Pair ℝ}

theorem term_zero (τ : ℝ) (hr : atZero r = u) (hρ : atZero ρ = u)
    (hu : Host u) (s : Pair ℝ) (i j : Site) :
    (Eval.term τ r s ρ i j).c =
      3 * ((s j).c / u j - (s i).c / u i) := by
  have hr' (k : Site) : (r k).c = u k := congrFun hr k
  have hρ' (k : Site) : (ρ k).c = u k := congrFun hρ k
  have hi := FlipJet.pos hu i
  have hj := FlipJet.pos hu j
  simp only [Eval.term,Eval.T,Eval.cube,div,plus,mul,DD.scale,sub,hr',hρ',zero_mul,add_zero,sub_zero]
  field_simp
  ring

theorem term_step (r s : Pair ℝ) (hc : ∀ i, 0 < (ρ i).c)
    (hp : ∀ i, 0 < full τ (ρ i)) (i j : Site)
    (he : ∀ i, full τ (ρ i) = Real.sqrt (atStep τ r i ^ 2 + τ * atStep τ s i ^ 2)) :
    full τ (Eval.term τ r s ρ i j) = wedge τ (atStep τ r) (atStep τ s) i j := by
  simp only [Eval.term]
  rw [div_full]
  · simp only [sub_full,mul_full,plus_full,T_full,scale_full,Eval.cube,he,wedge,atStep]
    ring
  · simp only [mul,Eval.cube]
    exact mul_pos (mul_pos (mul_pos (hc j) (hc j)) (hc j))
      (mul_pos (mul_pos (hc i) (hc i)) (hc i))
  · simp only [mul_full,Eval.cube]
    exact mul_pos (mul_pos (mul_pos (hp j) (hp j)) (hp j))
      (mul_pos (mul_pos (hp i) (hp i)) (hp i))

theorem kick_step (ha : a^2 = τ) (n : ℝ) (hm : τ * n = μ)
    (hr : ∀ i, 0 < (r i).c) (s : Pair ℝ)
    (hp : ∀ i, 0 < full τ (Eval.radii Real.sqrt τ r s i)) (u : U) (i : Site) :
    Native.kick (model u μ).l (pack a (atStep τ r) (atStep τ s)) i =
      a * full τ (Eval.phase (params u) τ n r s (Eval.radii Real.sqrt τ r s) i) := by
  let ρ := Eval.radii Real.sqrt τ r s
  have hc (j : Site) : 0 < (ρ j).c := by
    change 0 < atZero (Eval.radii Real.sqrt τ r s) j
    rw [radii_zero τ s hr]
    exact hr j
  have he (j : Site) :
      full τ (ρ j) = Real.sqrt (atStep τ r j ^ 2 + τ * atStep τ s j ^ 2) :=
    (radii_step ha s hr j).trans (radius ha _ _ _)
  have hl (j : Site) : pack a (atStep τ r) (atStep τ s) j ≠ 0 :=
    norm_pos_iff.mp ((hp j).trans_eq (radii_step ha s hr j))
  have hi : i - 1 = i + 2 := by exact (by decide : ∀ j : Site, j-1=j+2) i
  have hlc : full τ ⟨(params u).lc,n⟩ = (model u μ).l := by
    rw [full,hm]
    change val u FlipJet.critical + μ = (1 + 1/val u FlipJet.m₁)/9 + μ
    rw [← M2Series.lambda_critical]
    simp only [M2Series.model,Alternating.paper,add_zero]
  rw [Native.kick,hi,pair_exact ha _ _ _ _ (hl i) (hl _),pair_exact ha _ _ _ _ (hl i) (hl _)]
  simp only [Eval.phase,mul_full,plus_full,hlc]
  rw [term_step r s hc hp _ _ he,term_step r s hc hp _ _ he]
  ring

theorem trig_cos (ha : a^2 = τ) (k : DD ℝ) :
    Real.cos (a * full τ k) = full τ (Eval.trig tail false τ k) := by
  rw [cos_tail, mul_pow,ha, pow_two,Eval.trig]
  change _ = 1 + τ * _
  ring

theorem trig_sin (ha : a^2 = τ) (k : DD ℝ) :
    Real.sin (a * full τ k) = a * full τ (mul τ k (Eval.trig tail true τ k)) := by
  rw [sin_tail,mul_pow,ha,pow_two,mul_full,Eval.trig]
  change _ = a * (full τ k * (1 + τ * _))
  ring

theorem sync_step (ha : a^2 = τ) (l : ℝ) (r s k : Pair ℝ)
    (hk : ∀ i, Native.kick l (pack a (atStep τ r) (atStep τ s)) i = a * full τ (k i)) :
    Native.sync l (pack a (atStep τ r) (atStep τ s)) =
      pack a (atStep τ (Eval.outR tail τ r s k)) (atStep τ (Eval.outI tail τ r s k)) := by
  funext i
  simp only [Native.sync,Native.turn,hk]
  apply Complex.ext <;>
    simp only [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
      trig_cos ha,trig_sin ha,pack,atStep,Eval.outR,Eval.outI,sub_full,mul_full,T_full,plus_full]
  all_goals rw [← ha]; ring

theorem channel_zero (hu : Host u) (fx : FlipJet.Mu u u = u)
    (τ n : ℝ) (hr : atZero r = u) (hs : atZero s = FlipJet.Mu u (M2Series.mode u))
    (hρ : atZero ρ = u) (z : ℝ) (b : Bool) :
    BranchChart.dot (BranchChart.basis u b)
      (fun i => atZero (Eval.outI tail τ r s (Eval.phase (params u) τ n r s ρ)) i - u i*z) =
      -M2Series.main u b := by
  have hr' (i : Site) : (r i).c = u i := congrFun hr i
  have hs' (i : Site) : (s i).c = FlipJet.Mu u (M2Series.mode u) i := congrFun hs i
  have hk (i : Site) : (Eval.phase (params u) τ n r s ρ i).c = val u FlipJet.critical *
      (3 * ((s (i+1)).c / u (i+1) - (s i).c / u i) +
       3 * ((s (i+2)).c / u (i+2) - (s i).c / u i)) := by
    simp only [Eval.phase,mul,plus,term_zero τ hr hρ hu]
    rfl
  rw [← critical_projection hu fx b z]
  congr 1
  funext i
  simp only [atZero,Eval.outI,plus,mul,Eval.trig,hr',hs',hk]
  ring

end TriOctagon.ABC.Identity
