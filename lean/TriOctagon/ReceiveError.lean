module
public import TriOctagon.LaunchReference
public import TriOctagon.ReceiveProfile

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Probe
variable (b : Probe L)

open ReceivingEpisode

def u (s : ℝ) := b.Y⁻¹ • b.shift s
def error (s : ℝ) := b.Z⁻¹ • (b.shift s - b.ref s)
def du (s : ℝ) := b.Y⁻¹ • b.vel s
def de (s : ℝ) := b.Z⁻¹ • (b.vel s - b.velRef s)

theorem unit : ‖b.u 0‖ = 1 := by
  have hp := b.yp
  have hy : ‖b.shift 0‖ = b.Y := by
    apply (sq_eq_sq₀ (norm_nonneg _) hp.le).mp
    rw [b.init.1,WithLp.prod_norm_sq_eq_of_L2,b.y_sq]
    change ‖b.q₀‖^2 + ‖(0:Sample L)‖^2 = _
    simp [b.q_norm]
  rw [u,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hy,inv_mul_cancel₀ hp.ne']

theorem residual (s : ℝ) : ‖b.Y⁻¹ • b.w⁻¹ • b.p.N (b.shift s)‖ ≤
    nonlinear b.φ * ‖b.u s‖^2 := by
  have hy := b.yp
  have hw := b.wp
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),
    abs_of_pos (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (b.p.rem_bound _) (by positivity)) (by positivity)).trans_eq
  rw [← b.coefficient,u,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  field_simp

theorem loss_bound (s : ℝ) : ‖b.Z⁻¹ • b.w⁻¹ • b.loss s‖ ≤ b.realGain * |sin s| := by
  have hz := b.zp
  have hw := b.wp
  have he : ‖b.loss s‖ = ‖(sin s/b.w) • b.p.W b.f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:Six)‖^2 + _ = _
    simp [loss]
  rw [norm_smul,norm_smul,he,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity),abs_div,abs_of_pos hw]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (b.p.I_jet b.f).2.2 (by positivity)) (by positivity))
    (by positivity)).trans_eq
  unfold realGain
  field_simp

theorem work (s : ℝ) : ⟪b.u s,b.du s⟫ ≤ ‖b.u s‖ * (nonlinear b.φ * ‖b.u s‖^2) := by
  have hc : ⟪b.shift s,b.p.tanLin b.base (b.shift s) (b.jet s)⟫ = 0 :=
    b.p.tan_skew b.base (z:=b.shift s) (b.p.actual _).1
  have he : ⟪b.u s,b.du s⟫ = ⟪b.u s,b.Y⁻¹ • b.w⁻¹ • b.p.N (b.shift s)⟫ := by
    simp only [u,du,vel,real_inner_smul_left,real_inner_smul_right,inner_add_right,hc,mul_zero,zero_add]
  rw [he]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b.residual s) (norm_nonneg _))

theorem difference (s : ℝ) :
    ⟪b.error s,b.de s⟫ ≤ ‖b.error s‖ *
      (√2 * (nonlinear b.φ * ‖b.u s‖^2) + b.realGain * |sin s|) := by
  have hc : ⟪b.shift s - b.ref s,
      b.p.tanLin b.base (b.shift s - b.ref s) (b.jet s - b.waveRate s)⟫ = 0 :=
    b.p.tan_skew b.base (z:=b.shift s-b.ref s)
      (b.p.diff_lin (b.p.actual _).1 (b.linear_ref s))
  have he : ⟪b.error s,b.de s⟫ =
      ⟪b.error s,b.Z⁻¹ • b.w⁻¹ • b.p.N (b.shift s) + b.Z⁻¹ • b.w⁻¹ • b.loss s⟫ := by
    rw [← b.p.tan_sub,inner_sub_right] at hc
    simp only [error,de,vel,velRef,real_inner_smul_left,real_inner_smul_right,
      inner_add_right,inner_sub_right,sub_eq_zero.mp hc]
    ring
  have hz := b.zp
  have h : ‖b.Z⁻¹ • b.w⁻¹ • b.p.N (b.shift s)‖ ≤ √2*(nonlinear b.φ * ‖b.u s‖^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (b.residual s) (sqrt_nonneg _))
    rw [b.yz,norm_smul,norm_smul ((√2*b.Z)⁻¹),Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (by positivity),abs_of_pos (by positivity)]
    apply le_of_eq
    field_simp
  rw [he]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add h (b.loss_bound s))) (norm_nonneg _))

theorem estimate {s : ℝ} (hs : s ∈ Set.Icc 0 (2*π)) :
    ‖b.shift s - b.ref s‖ < b.Z/10 := by
  have hd (t : ℝ) : HasDerivAt b.u (b.du t) t := (b.moving t).const_smul b.Y⁻¹
  have he (t : ℝ) : HasDerivAt b.error (b.de t) t :=
    ((b.moving t).sub (b.reference t)).const_smul b.Z⁻¹
  have hs' := (regime b.hf b.g_small).2.2.2.2.1
  have h₀ : b.error 0 = 0 := by rw [error,b.init.2,sub_self,smul_zero]
  have hh := uniform (sqrt_nonneg _) b.propagate hs hs' hd b.unit (fun t _ => b.work t)
    he h₀ (fun t _ => b.difference t)
  rw [error,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b.zp),
      inv_mul_lt_iff₀ b.zp] at hh
  linarith

end Probe
end TriOctagon.EmptyLaunch
