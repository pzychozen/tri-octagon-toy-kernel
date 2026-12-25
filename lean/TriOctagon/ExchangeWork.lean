module

public import TriOctagon.ExchangeFrame

/-! Site regularity and work identities for arbitrary L² carrier preparations. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PeriodicExchange
open MeasureTheory Filter Topology ContinuousLinearMap
open scoped RealInnerProductSpace NNReal
variable {L : ℝ} [Fact (0 < L)]
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable [CompleteSpace E] [CompleteSpace F]
variable {B : F →L[ℝ] Field L} {D : E →L[ℝ] E →L[ℝ] F} {n m c : ℝ}
variable {q : State L E F} {v : ℝ → State L E F}
variable (hv : Mild.Trajectory (free c) (feedback B D n m) q v)


include hv in
theorem site_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : State L E F →L[ℝ] G) (hs : ∀ t x, P (free c t x) = P x) (t : ℝ) :
    HasDerivAt (fun s => P (v s)) (P (feedback B D n m (v t))) t := by
  have h := Mild.derivative (free_group c) (port B D n m) hv t
  rw [Mild.frame,(free_group c).add,add_neg_cancel,(free_group c).zero] at h
  simpa only [Function.comp_def,hs] using P.hasFDerivAt.comp_hasDerivAt t h

include hv in
theorem site_C1 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (P : State L E F →L[ℝ] G) (hs : ∀ t x, P (free c t x) = P x) :
      ContDiff ℝ 1 (fun t => P (v t)) := by
    have hD := site_deriv hv P hs
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hD t).differentiableAt, ?_⟩
    rw [show deriv (fun t => P (v t)) = fun t => P (feedback B D n m (v t)) from
      funext fun t => (hD t).deriv]
    exact P.continuous.comp ((port B D n m).cont.comp hv.1)

include hv in
theorem sites_C1 : ContDiff ℝ 1 (fun t => core (v t)) ∧ ContDiff ℝ 1 (fun t => load (v t)) :=
  ⟨site_C1 hv core (fun _ _ => rfl),site_C1 hv load (fun _ _ => rfl)⟩

def nativeStock (q : State L E F) := ‖core q‖^2 / 2
def receiverStock (q : State L E F) := ‖load q‖^2 / 2
def carrierStock (q : State L E F) := (‖pressure q‖^2 + ‖flux q‖^2) / 2

omit [CompleteSpace E] [CompleteSpace F] in
theorem stocks (x : State L E F) :
    nativeStock x + receiverStock x + carrierStock x = ‖x‖^2 / 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.fst.fst‖^2/2 + ‖x.fst.snd‖^2/2 +
    (‖mix x.snd.fst x.snd.snd‖^2 + ‖mix x.snd.fst (-x.snd.snd)‖^2)/2 = _
  rw [mix_sq]
  ring

def debit (B : F →L[ℝ] Field L) (D : E →L[ℝ] E →L[ℝ] F) (n : ℝ) (x : State L E F) :=
  n * ⟪D (core x) (core x),readPort B x⟫
def credit (B : F →L[ℝ] Field L) (m : ℝ) (x : State L E F) :=
  m * ⟪load x,readPort B x⟫

include hv in
theorem work_derivative (t : ℝ) :
    HasDerivAt (fun s => nativeStock (v s)) (-debit B D n (v t)) t ∧
    HasDerivAt (fun s => receiverStock (v s)) (credit B m (v t)) t := by
  constructor
  · have h := ((site_deriv hv core (fun _ _ => rfl) t).norm_sq.div_const 2)
    rw [feedback_eq,map_add,map_add] at h
    change HasDerivAt _ (2 * ⟪core (v t), -(n/2) •
      (jac D (core (v t))).adjoint (readPort B (v t)) + 0 + 0⟫ / 2) t at h
    rw [add_zero,add_zero,real_inner_smul_right,adjoint_inner_right,jac,add_apply,
      add_apply,flip_apply,inner_add_left] at h
    unfold nativeStock debit
    convert h using 1
    ring
  · have h := ((site_deriv hv load (fun _ _ => rfl) t).norm_sq.div_const 2)
    rw [feedback_eq,map_add,map_add] at h
    change HasDerivAt _ (2 * ⟪load (v t), (0:F) + m • readPort B (v t) + 0⟫ / 2) t at h
    rw [add_zero,zero_add,real_inner_smul_right] at h
    unfold receiverStock credit
    convert h using 1
    ring

include hv in
theorem integrated (a b : ℝ) :
    nativeStock (v b) - nativeStock (v a) = -(∫ t in a..b, debit B D n (v t)) ∧
    carrierStock (v b) - carrierStock (v a) =
      ∫ t in a..b, debit B D n (v t) - credit B m (v t) ∧
    receiverStock (v b) - receiverStock (v a) = ∫ t in a..b, credit B m (v t) := by
  have hv' := hv.1
  have dn : Continuous (fun t => debit B D n (v t)) := by unfold debit; fun_prop
  have dr : Continuous (fun t => credit B m (v t)) := by unfold credit; fun_prop
  have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (work_derivative hv t).1) (dn.neg.intervalIntegrable a b)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (work_derivative hv t).2) (dr.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at hn
  refine ⟨hn.symm,?_,hr.symm⟩
  rw [intervalIntegral.integral_sub (dn.intervalIntegrable a b) (dr.intervalIntegrable a b)]
  have h := Mild.conserved (free_group c) (port B D n m) hv
  have ha := stocks (v a)
  have hb := stocks (v b)
  rw [h] at ha hb
  linarith

section BothDirections
variable {S : ℝ → E ≃ₗᵢ[ℝ] E} {J : E → E}

-- Reverse the free translation and perturbation together.
omit [CompleteSpace E] in
theorem reverse_time {x : E} {u : ℝ → E} (hu : Mild.Trajectory S J x u) :
    Mild.Trajectory (fun t => S (-t)) (fun y => -J y) x (fun t => u (-t)) := by
  refine ⟨hu.1.comp continuous_id.neg,fun t => ?_⟩
  dsimp only
  rw [hu.2 (-t)]
  congr 1
  let f := fun s => S (-t-s) (J (u s))
  have he : (fun s => S (-(t-s)) (-J (u (-s)))) = fun s => -f (-s) := by
    funext s
    simp only [f, map_neg,show -(t-s) = -t- -s by ring]
  rw [he,intervalIntegral.integral_neg,intervalIntegral.integral_comp_neg f,neg_zero,
    intervalIntegral.integral_symm 0 (-t),neg_neg]

theorem dependence_both (h : Mild.Free S) (b : Mild.Port J) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ u v,
      Mild.Trajectory S J x u → Mild.Trajectory S J y v → ∀ t : ℝ,
      dist (u t) (v t) ≤ dist x y * Real.exp (K*|t|) := by
  have hh : Mild.Free (fun t => S (-t)) := by
    refine ⟨fun x => by rw [neg_zero,h.zero],fun s t x => ?_,
      h.joint.comp (continuous_fst.neg.prodMk continuous_snd)⟩
    rw [h.add,neg_add]
  have bb : Mild.Port (fun y => -J y) := by
    refine ⟨b.cont.neg,fun y => by rw [inner_neg_right,b.work,neg_zero],fun d hd => ?_⟩
    obtain ⟨K,L,hk,hl⟩ := b.bounds d hd
    exact ⟨K,L,hk.neg,fun y hy => by rw [norm_neg]; exact hl y hy⟩
  obtain ⟨K,hk⟩ := Mild.dependence h b hr
  obtain ⟨M,hm⟩ := Mild.dependence hh bb hr
  refine ⟨max K M,fun x y hx hy u v hu hv t => ?_⟩
  have hle (d : ℝ≥0) (hd : d ≤ max K M) : dist x y * Real.exp (d*|t|) ≤
      dist x y * Real.exp ((max K M : ℝ≥0)*|t|) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd (abs_nonneg t))) dist_nonneg
  rcases le_total 0 t with ht|ht
  · apply le_trans _ (hle K (le_max_left _ _))
    rw [abs_of_nonneg ht]
    exact hk x y hx hy u v hu hv t ht
  · apply le_trans _ (hle M (le_max_right _ _))
    rw [abs_of_nonpos ht]
    simpa only [neg_neg] using hm x y hx hy _ _ (reverse_time hu) (reverse_time hv) (-t)
      (neg_nonneg.mpr ht)
end BothDirections

end TriOctagon.PeriodicExchange
