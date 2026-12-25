module

public import TriOctagon.ABCIdentityGauge

/-! For positive parameter the divided formula computes the native quotient
residual in all five coordinates. The only additional guards are the three
prestage radii and the modulus of the common anchor. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Identity
open FlipArithmetic DD Alternating
open Strip (V)

theorem exact_formula {u : U} {μ : ℝ} {x : V}
    (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hm : 0 < μ) (hn : 0 < ν x) (safe : Safe Real.sqrt tail (params u) μ (unscale x)) :
    Eval.formula Real.sqrt tail (params u) μ (unscale x) = ordinary u μ x := by
  let τ := t μ x
  let a := Real.sqrt τ
  let B := Eval.b (params u) (unscale x 3)
  let r := Eval.pr (params u) τ (realPart x) B
  let h := Eval.pi (params u) τ (realPart x) B
  let ρ := Eval.radii Real.sqrt τ r h
  let k := Eval.phase (params u) τ (ν x) r h ρ
  let y := Eval.outR tail τ r h k
  let z := Eval.outI tail τ r h k
  let hr := Eval.anchor u y
  let hi := Eval.anchor u z
  let d := Eval.den Real.sqrt τ hr hi
  let R := Eval.qr τ y z hr hi d
  let H := Eval.qi τ y z hr hi d
  have ht : 0 < τ := div_pos hm hn
  have ha : a^2 = τ := Real.sq_sqrt ht.le
  have hp : ∀ i, 0 < full τ (ρ i) := safe.1
  have hd : 0 < full τ d := safe.2
  have er : atZero r = u := rfl
  have eh : atZero h = FlipJet.Mu u (M2Series.mode u) := pi_zero u τ (realPart x) B
  have hrpos (i : Site) : 0 < (r i).c := FlipJet.pos hu i
  have eρ : atZero ρ = u := radii_zero τ h hrpos
  have ey : atZero y = u := by
    funext i
    simp only [y,atZero,Eval.outR,sub,mul,Eval.T,Eval.trig,mul_one,zero_mul,sub_zero]
    rfl
  have eR : atZero R = u := qr_zero hu ey τ z
  have eH (b : Bool) :
      BranchChart.dot (BranchChart.basis u b) (atZero H) = -M2Series.main u b := by
    have hh : atZero H = fun i => atZero z i - u i*(hi.c/hr.c) := qi_zero hu ey τ z
    rw [hh]
    exact channel_zero hu fx τ (ν x) er eh eρ (hi.c/hr.c) b
  have hs : Native.pre (1/20) (1/5) (M2Series.model u).k
      (BranchChart.slice u (chart u μ x)) = pack a (atStep τ r) (atStep τ h) :=
    stage_step fx ha (Real.sqrt_nonneg _)
  have hk (i : Site) :
      Native.kick (model u μ).l (pack a (atStep τ r) (atStep τ h)) i = a * full τ (k i) :=
    kick_step ha (ν x) (div_mul_cancel₀ μ hn.ne') hrpos h hp u i
  have hs' : F (model u μ) (BranchChart.slice u (chart u μ x)) =
      pack a (atStep τ y) (atStep τ z) := by
    change Native.sync (model u μ).l (Native.pre (1/20) (1/5) (M2Series.model u).k
      (BranchChart.slice u (chart u μ x))) = _
    rw [hs]
    exact sync_step ha _ r h k hk
  have hq : quotient (model u μ) (BranchChart.slice u (chart u μ x)) =
      pack a (atStep τ R) (atStep τ H) := by
    rw [quotient,hs']
    exact gauge_step (p := model u μ) ha hu ey z hd
  exact result_eq ht eR eH hq

end TriOctagon.ABC.Identity
