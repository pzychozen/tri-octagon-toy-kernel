module
public import TriOctagon.LaunchControl
public import TriOctagon.ExchangeWork
public import TriOctagon.CarrierWork

/-! Intrinsic finite-width periodic contact profiles. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TentMetric
open PeriodicExchange MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)] {ε : ℝ}

theorem radius (s : AddCircle L) {x : ℝ} (h : |x| ≤ L/2) :
    dist (s + (x : AddCircle L)) s = |x| := by
  have hL : 0 < L := Fact.out
  rw [dist_eq_norm,add_sub_cancel_left,AddCircle.norm_coe_eq_abs_iff L hL.ne',abs_of_pos hL]
  exact h

theorem norm_profile (s : AddCircle L) (he : 0 < ε) (hl : ε ≤ L/2) :
    ‖profile ε s‖^2 = 2/(3*ε) := by
  have hL : 0 < L := Fact.out
  let f (x : ℝ) := (tent ε s (s + (x : AddCircle L)))^2
  have hf : Continuous f := by unfold f; fun_prop
  have hr : (∫ x in (0:ℝ)..L/2, f x) = ∫ x in (0:ℝ)..ε, (CarrierWork.halfTent ε x)^2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 ε) (hf.intervalIntegrable ε (L/2))]
    have hz : (∫ x in ε..L/2, f x) = 0 := by
      rw [← intervalIntegral.integral_zero (a:=ε) (b:=L/2) (E:=ℝ) (μ:=volume)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hl] at hx
      have hp : |x| = x := abs_of_pos (he.trans_le hx.1)
      have hm : 1-x/ε ≤ 0 := sub_nonpos.mpr ((one_le_div he).mpr hx.1)
      simp only [f,tent,ContinuousMap.coe_mk,radius s (hp.trans_le hx.2),hp,max_eq_right hm,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    rw [hz,add_zero]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le he.le] at hx
    have hp : |x| = x := abs_of_nonneg hx.1
    have hm : 0 ≤ 1-x/ε := sub_nonneg.mpr ((div_le_one he).mpr hx.2)
    simp only [f,tent,ContinuousMap.coe_mk,radius s (hp.trans_le (hx.2.trans hl)),hp,max_eq_left hm]
    simp only [
      CarrierWork.halfTent,div_eq_inv_mul]
  have heven (x : ℝ) : f (-x) = f x := by
    simp only [f,tent,ContinuousMap.coe_mk,dist_eq_norm,add_sub_cancel_left,
      AddCircle.coe_neg,norm_neg]
  have hb : (∫ x in -(L/2)..0, f x) = ∫ x in (0:ℝ)..L/2, f x := by
    simpa only [heven,neg_zero] using
      (intervalIntegral.integral_comp_neg (a:=0) (b:=L/2) f).symm
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have ha : (∫ x, ⟪profile ε s x,profile ε s x⟫) = ∫ x, (tent ε s x)^2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume (tent ε s)] with x h
    simp only [profile,h,Real.inner_apply,sq]
  rw [ha,← (measurePreserving_add_left volume s).integral_comp
    (MeasurableEquiv.addLeft s).measurableEmbedding,
    ← AddCircle.intervalIntegral_preimage L (-(L/2)),show -(L/2)+L=L/2 by ring]
  change (∫ x in -(L/2)..L/2, f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-(L/2)) 0) (hf.intervalIntegrable 0 (L/2)),hb,hr,← two_mul]
  exact (CarrierWork.tent_integrals he).2

structure Contact (L ε a : ℝ) : Prop where
  width : 0 < ε
  gap : ε < a
  shortest : 2*a ≤ L/2

variable {a : ℝ}

theorem separation (h : Contact L ε a) :
    2*ε < dist ((L/2-a : ℝ) : AddCircle L) ((L/2+a : ℝ) : AddCircle L) := by
  have hL : 0 < L := Fact.out
  have hp := h.width.trans h.gap
  rw [dist_eq_norm,← AddCircle.coe_sub,show L/2-a-(L/2+a)=-(2*a) by ring,
    AddCircle.coe_neg,norm_neg,(AddCircle.norm_coe_eq_abs_iff L hL.ne').mpr
      (by rw [abs_of_pos (by positivity : 0 < 2*a),abs_of_pos hL]; exact h.shortest),
    abs_of_pos (by positivity : 0 < 2*a)]
  linarith [h.gap]

def supported (s : AddCircle L) (ε : ℝ) (u : Field L) :=
  ∀ᵐ x, ε < dist x s → u x = 0

theorem profile_support (s : AddCircle L) (he : 0 < ε) :
    supported s ε (profile ε s) := by
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume (tent ε s)] with x hx ha
  rw [profile,hx]
  have hn : 1 - dist x s / ε ≤ 0 := sub_nonpos.mpr ((one_le_div he).mpr ha.le)
  simp only [tent,ContinuousMap.coe_mk,max_eq_right hn,mul_zero]

theorem apart {s t : AddCircle L} {u v : Field L} (hu : supported s ε u)
    (hv : supported t ε v) (hst : 2*ε < dist s t) : ⟪u,v⟫ = 0 := by
  rw [L2.inner_def,← integral_zero (AddCircle L) ℝ]
  apply integral_congr_ae
  filter_upwards [hu,hv] with x hx hy
  rcases lt_or_ge ε (dist x s) with h | h
  · rw [hx h,inner_zero_left]
  · rw [hy (by linarith [dist_triangle s x t,dist_comm x s]),inner_zero_right]

theorem spread_norm {u v : Field L} {m : ℝ} (hu : ‖u‖^2 = m) (hv : ‖v‖^2 = m)
    (ho : ⟪u,v⟫ = 0) (z : Two) : ‖spread u v z‖^2 = m * ‖z‖^2 := by
  change ‖z.fst • u + z.snd • v‖^2 = _
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
    norm_smul,norm_smul,mul_pow,mul_pow,hu,hv,WithLp.prod_norm_sq_eq_of_L2]
  ring

theorem mass (h : Contact L ε a) (z : Two) :
    ‖tents L ε a z‖^2 = (2/(3*ε))*‖z‖^2 := by
  have hl : ε ≤ L/2 := by linarith [h.width,h.gap,h.shortest]
  exact spread_norm (norm_profile _ h.width hl) (norm_profile _ h.width hl)
    (apart (profile_support _ h.width) (profile_support _ h.width) (separation h)) z

end TriOctagon.TentMetric
