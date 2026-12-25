module

public import TriOctagon.ABCIdentityKick

/-! The residual subtracts exactly the constant real term and the
coefficient of the linear imaginary term *after* the common gauge. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD Alternating
open Eval (Pair)
open Strip (V)

variable {τ a μ : ℝ} {u : U} {r s : Pair ℝ} {x : V}

theorem anchor_step (u : U) (τ : ℝ) (r : Pair ℝ) :
    full τ (Eval.anchor u r) = BranchChart.dot u (atStep τ r) := by
  simp only [Eval.anchor,plus_full,scale_full,BranchChart.dot,atStep]

theorem anchor_pos (hu : Host u) (hr : atZero r = u) :
    0 < (Eval.anchor u r).c := by
  change 0 < BranchChart.dot u (atZero r)
  rw [hr,BranchChart.dot]
  exact add_pos (add_pos (mul_pos (FlipJet.pos hu 0) (FlipJet.pos hu 0))
    (mul_pos (FlipJet.pos hu 1) (FlipJet.pos hu 1))) (mul_pos (FlipJet.pos hu 2) (FlipJet.pos hu 2))

theorem gauge_step (ha : a^2 = τ) {p : Model} (hu : Host p.u)
    (hr : atZero r = p.u) (s : Pair ℝ)
    (hd : 0 < full τ (Eval.den Real.sqrt τ (Eval.anchor p.u r) (Eval.anchor p.u s))) :
    let ar := Eval.anchor p.u r
    let ai := Eval.anchor p.u s
    let den := Eval.den Real.sqrt τ ar ai
    gauge p (pack a (atStep τ r) (atStep τ s)) =
    pack a (atStep τ (Eval.qr τ r s ar ai den)) (atStep τ (Eval.qi τ r s ar ai den)) := by
  have h₀ := anchor_pos hu hr
  have h₁ := (den_zero τ (Eval.anchor p.u s) h₀).symm ▸ h₀
  have he : full τ (Eval.den Real.sqrt τ (Eval.anchor p.u r) (Eval.anchor p.u s)) =
      ‖Alternating.anchor p (pack a (atStep τ r) (atStep τ s))‖ := by
    rw [anchor_norm ha,den_step (by rw [← ha]; positivity) _ h₀,anchor_step,anchor_step]
  rw [gauge_pack ha]
  dsimp only
  congr 1
  · funext i
    simp only [atStep,Eval.qr]
    rw [div_full _ _ h₁ hd,he,plus_full,mul_full,mul_full,mul_full,T_full,
      anchor_step,anchor_step]
  · funext i
    simp only [atStep,Eval.qi]
    rw [div_full _ _ h₁ hd,he,sub_full,mul_full,mul_full,anchor_step,anchor_step]

theorem qr_zero (hu : Host u) (hr : atZero r = u) (τ : ℝ) (s : Pair ℝ) :
    let ar := Eval.anchor u r
    let ai := Eval.anchor u s
    atZero (Eval.qr τ r s ar ai (Eval.den Real.sqrt τ ar ai)) = u := by
  have hc := anchor_pos hu hr
  dsimp only
  funext i
  have hi : (r i).c = u i := congrFun hr i
  simp only [atZero,Eval.qr,div,plus,mul,Eval.T,zero_mul,add_zero,den_zero τ _ hc,hi]
  exact mul_div_cancel_right₀ _ hc.ne'

theorem qi_zero (hu : Host u) (hr : atZero r = u) (τ : ℝ) (s : Pair ℝ) :
    let ar := Eval.anchor u r
    let ai := Eval.anchor u s
    atZero (Eval.qi τ r s ar ai (Eval.den Real.sqrt τ ar ai)) =
      fun i => atZero s i - u i*(ai.c/ar.c) := by
  have hc := anchor_pos hu hr
  dsimp only
  funext i
  have hi : (r i).c = u i := congrFun hr i
  simp only [atZero,Eval.qi,div,sub,mul,den_zero τ _ hc,hi]
  field_simp

theorem imaginary (u : U) (a τ : ℝ) (s : Pair ℝ) (b : Bool)
    (h : BranchChart.dot (BranchChart.basis u b) (atZero s) = -M2Series.main u b) :
    BranchChart.dot (BranchChart.basis u b) (fun i => a*atStep τ s i) =
      a*(-M2Series.main u b + τ*Eval.dot ((params u).V b) (fun i => (s i).d)) := by
  rw [← h, p_V]
  simp only [atStep,atZero,full,BranchChart.dot,Eval.dot]
  ring

theorem result_eq (ht : 0 < t μ x)
    (hr : atZero r = u) (hs : ∀ b, BranchChart.dot (BranchChart.basis u b) (atZero s) =
      -M2Series.main u b)
    (hq : quotient (model u μ) (BranchChart.slice u (chart u μ x)) =
      pack (Real.sqrt (t μ x)) (atStep (t μ x) r) (atStep (t μ x) s)) :
    Eval.result (params u) (realPart x) (unscale x 3) r s = ordinary u μ x := by
  have hR (i : Site) :
      (r i).d - unscale x (StripGraph.coord i) =
      (atStep (t μ x) r i - u i - t μ x * unscale x (StripGraph.coord i)) / t μ x := by
    have hi : (r i).c = u i := congrFun hr i
    rw [atStep,full,hi]
    field_simp
    ring
  have hI (b : Bool) :
      Eval.dot ((params u).V b) (fun i => (s i).d) + unscale x 3 * (params u).perp b =
      (BranchChart.dot (BranchChart.basis u b) (fun i => Real.sqrt (t μ x) * atStep (t μ x) s i) +
      Real.sqrt (t μ x) * (M2Series.main u b + t μ x * unscale x 3 * M2Series.other u b)) /
      Real.sqrt (t μ x) ^ 3 := by
    rw [imaginary u _ _ s b (hs b),p_perp,
      pow_succ (Real.sqrt _) 2,Real.sq_sqrt ht.le]
    field_simp
    ring
  funext i
  change _ = (BranchChart.proj u (quotient (model u μ) (BranchChart.slice u (chart u μ x))) i -
    Strip.reflect (chart u μ x) i) / _
  rw [hq]
  fin_cases i
  · exact hR 0
  · exact hR 1
  · exact hR 2
  · change _ = (BranchChart.dot (BranchChart.basis u false)
        (fun i => Real.sqrt (t μ x) * atStep (t μ x) s i) -
        -(Real.sqrt (t μ x) * (val u FlipJet.q₁ - t μ x * unscale x 3 * val u FlipJet.q₂))) /
      Real.sqrt (t μ x) ^ 3
    rw [sub_neg_eq_add,sub_eq_add_neg,← mul_neg]
    exact hI false
  · change _ = (BranchChart.dot (BranchChart.basis u true)
        (fun i => Real.sqrt (t μ x) * atStep (t μ x) s i) -
        -(Real.sqrt (t μ x) * (val u FlipJet.q₂ + t μ x * unscale x 3 * val u FlipJet.q₁))) /
      Real.sqrt (t μ x) ^ 3
    rw [sub_neg_eq_add]
    exact hI true

end TriOctagon.ABC.Identity
