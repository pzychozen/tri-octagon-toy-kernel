module
public import TriOctagon.LaunchEigen

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Probe
variable (b : Probe L)

open ReceivingEpisode

def Y := √(4*b.C)
def Z := √(2*b.C)
def A := b.p.r * ‖b.f‖ / (b.w*b.Z)
def realGain := b.p.c*b.p.d*‖b.f‖ / (b.w^2*b.Z)

theorem yp : 0 < b.Y := by have := b.C_pos; unfold Y; positivity
theorem zp : 0 < b.Z := by have := b.C_pos; unfold Z; positivity
theorem y_sq : b.Y^2 = 4*b.C := sq_sqrt (mul_nonneg (by norm_num) b.C_pos.le)
theorem z_sq : b.Z^2 = 2*b.C := sq_sqrt (mul_nonneg (by norm_num) b.C_pos.le)

theorem yz : b.Y = √2*b.Z := by
  apply (sq_eq_sq₀ b.yp.le (mul_nonneg (sqrt_nonneg _) b.zp.le)).mp
  rw [mul_pow,sq_sqrt (by norm_num),b.y_sq,b.z_sq]; ring

theorem coefficient : b.p.coeff*b.Y/b.w = nonlinear b.φ := by
  have hn := b.p.hn
  have hk := b.p.gain_pos
  have hr := b.p.rp
  have hw := b.wp
  have hy := b.yp
  have hh := b.hr
  rw [Setup.rate,(Setup.prepared b.ha b.hx b.hy).1] at hh
  unfold Setup.coeff nonlinear
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [div_pow,mul_pow,b.y_sq,sq_sqrt (by have := cos_le_one b.φ; nlinarith)]
  rw [div_eq_iff (by positivity : b.w^2 ≠ 0),b.w_sq,C]
  linear_combination -(2/3)*(1-cos b.φ) * hh

theorem A_sq : b.A^2 = (15/17)*cos (b.φ/2)^2 := by
  have hw := b.wp
  have hz := b.zp
  have hs : sin b.φ^2 = (1-cos b.φ)*(2*cos (b.φ/2)^2) := by
    have hc := cos_two_mul (b.φ/2)
    rw [show 2*(b.φ/2)=b.φ by ring] at hc
    rw [show sin b.φ^2 = 1-cos b.φ^2 by linarith [sin_sq_add_cos_sq b.φ]]
    linear_combination (1-cos b.φ)*hc
  rw [A,div_pow,div_eq_iff (by positivity : (b.w*b.Z)^2 ≠ 0),
    mul_pow,mul_pow,b.w_sq,b.f_norm,b.z_sq,C,hs]
  linear_combination b.α * ((1-cos b.φ)*(2*cos (b.φ/2)^2)) * b.rate

theorem A_val : b.A = nRate*cos (b.φ/2) := by
  have hr := b.p.rp
  have hw := b.wp
  have hz := b.zp
  have hc : 0 < cos (b.φ/2) := by
    nlinarith [one_sub_sq_div_two_le_cos (x := b.φ/2),b.hf.1,b.hf.2]
  unfold nRate
  apply (sq_eq_sq₀ (by unfold A; positivity) (by positivity)).mp
  rw [b.A_sq,mul_pow,sq_sqrt (by norm_num)]

theorem r_val : b.p.k*b.p.r/b.w = rRate := by
  have hw := b.wp
  have hn := b.hn
  rw [b.hk,rRate]
  apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
  rw [div_pow,div_eq_iff (by positivity : b.w^2 ≠ 0),b.w_sq,sq_sqrt (by norm_num)]
  ring

theorem propagate : b.realGain ∈ Set.Icc 0 (1/100) := by
  have hw := b.wp
  have hn := b.hn
  have hc := b.p.hc
  have hd := b.p.dp
  have hr := b.p.rp
  have hz := b.zp
  have he : b.realGain = (b.g * (b.ν / b.w))*b.A := by
    unfold realGain g A
    field_simp
  have hu : b.ν/b.w*nRate ≤ 1 := by
    apply (sq_le_sq₀ (by unfold nRate; positivity) zero_le_one).mp
    rw [mul_pow,div_pow,nRate,sq_sqrt (by norm_num)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < b.w^2),b.w_sq]
    linarith [sq_nonneg b.ν]
  refine ⟨by unfold realGain; positivity,?_⟩
  rw [he,b.A_val,← mul_assoc,mul_assoc b.g]
  have hg := b.g_small
  exact (mul_le_of_le_one_right (mul_nonneg hg.1.le (by unfold nRate; positivity))
    (cos_le_one _)).trans ((mul_le_of_le_one_right hg.1.le hu).trans hg.2)

theorem access : 1053/4096*b.C < b.p.energy (1/b.ν) := by
  obtain ⟨hφ,_,_,hs,_⟩ := regime b.hf b.g_small
  refine (Setup.access b.ha b.hf.1 hφ b.hx b.hy b.hn b.hr ?_).2.2
  have hn := b.hn
  have hr := b.p.rp
  rw [g,div_pow] at hs
  have ht := (div_lt_iff₀ (by positivity : 0 < (b.p.r*b.ν)^2)).mp
    (show (b.p.c*b.p.d)^2/(b.p.r*b.ν)^2 < (1/2:ℝ)^2-1/9 by linarith)
  have hh : b.p.k^2*b.p.r^4 = (b.ν/3)^2*b.p.r^2 := by
    rw [← b.hk]
    ring
  rw [hh]
  linarith

end Probe
end TriOctagon.EmptyLaunch
