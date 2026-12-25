module
public import TriOctagon.LaunchTangent

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

structure Probe (L : ℝ) [Fact (0 < L)] where
  p : Setup L
  α : ℝ
  φ : ℝ
  ν : ℝ
  ha : 0 < α
  hf : φ ∈ Set.Ioc 0 (1/100)
  hx : p.x = √α • LaunchLaw.coherent φ
  hy : p.δ = π/4
  hn : 0 < ν
  hr : ν^2 = p.rate
  hk : p.k * p.r = ν/3
  hg : p.c*p.d/(p.r*ν) ≤ 1/100

namespace Probe
variable (b : Probe L)

def base : Six := √b.α • LaunchLaw.coherent 0
def link := b.p.T b.base
def e : Six := WithLp.toLp 2 ![0,0,0,1,-1,0]
def e₃ : Six := WithLp.toLp 2 ![0,0,0,1,0,0]
def ell := b.link e₃
def omegaSq := 2*‖b.ell‖^2
def w := ReceivingEpisode.accessAngle*b.ν
def g := b.p.c*b.p.d/(b.p.r*b.ν)
def C := b.α*(1-cos b.φ)
def q₀ := √2 • (b.p.x - b.base)
def f := b.link b.q₀

theorem g_small : b.g ∈ Set.Ioc 0 (1/100) := by
  refine ⟨?_,b.hg⟩
  have hc := b.p.hc
  have hd := b.p.dp
  have hr := b.p.rp
  have hn := b.hn
  unfold g
  positivity

theorem C_pos : 0 < b.C := mul_pos b.ha (sub_pos.mpr
  (Episode.cos_bound b.hf.1 (ReceivingEpisode.regime b.hf b.g_small).1).2)

theorem wp : 0 < b.w := mul_pos
  (ReceivingEpisode.regime b.hf b.g_small).2.1 b.hn

theorem w_sq : b.w^2 = 17/18*b.ν^2 := by
  rw [w,mul_pow,ReceivingEpisode.accessAngle,sq_sqrt (by norm_num)]

theorem zero_drive (z : Six) : b.p.D z b.base = 0 := by
  have he := LaunchLaw.norm_reg b.p.g b.p.b b.p.δ z b.base
  have hh : ‖b.p.D z b.base‖^2 = 0 := by
    rw [Setup.D,he]
    simp [LaunchLaw.X,LaunchLaw.Y,LaunchLaw.Z,base,LaunchLaw.coherent]
  simpa using hh

theorem link_one (z : Six) : b.link z = (b.p.n/√2) • (b.p.D b.base z) := by
  simp only [link,Setup.T,smul_apply,jac,add_apply,flip_apply,b.zero_drive,add_zero]

theorem link_rank (z : Six) : b.link z = (z 3-z 4) • b.ell := by
  rw [ell,b.link_one,b.link_one,smul_comm (z 3-z 4)]
  apply congrArg (fun v : Two => (b.p.n/√2) • v)
  let D := registration b.p.g b.p.b (π/4)
  rw [Setup.D,b.hy]
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (D b.base z).fst = ((z 3-z 4) • D b.base e₃).fst
    unfold D
    rw [WithLp.smul_fst,(LaunchLaw.components _ _ _ _ _).1,(LaunchLaw.components _ _ _ _ e₃).1]
    simp [LaunchLaw.X,LaunchLaw.Y,LaunchLaw.Z,sin_pi_div_four,cos_pi_div_four,base,e₃,
      LaunchLaw.coherent]
    ring
  · change (D b.base z).snd = ((z 3-z 4) • D b.base e₃).snd
    unfold D
    rw [WithLp.smul_snd,(LaunchLaw.components _ _ _ _ _).2,(LaunchLaw.components _ _ _ _ e₃).2]
    simp [LaunchLaw.X,LaunchLaw.Y,LaunchLaw.Z,sin_pi_div_four,cos_pi_div_four,base,e₃,
      LaunchLaw.coherent]
    ring

theorem dual (y : Two) : b.link.adjoint y = ⟪y,b.ell⟫ • e := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,b.link_rank,real_inner_smul_right,real_inner_smul_left]
  have he : ⟪e,x⟫ = x 3-x 4 := by
    simp [e,PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  rw [he,mul_comm]

theorem eigen : b.link (b.link.adjoint b.f) = b.omegaSq • b.f := by
  rw [b.dual,map_smul,b.link_rank e,f,b.link_rank b.q₀,real_inner_smul_left,
    real_inner_self_eq_norm_sq,omegaSq]
  have he : e 3-e 4 = 2 := by norm_num [e]
  rw [he]
  module

theorem ell_sq : ‖b.ell‖^2 = b.p.n^2 * b.α * (b.p.g*b.p.b)^2 * 5/7 := by
  rw [ell,b.link_one,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,
    sq_sqrt (by norm_num),Setup.D,b.hy,LaunchLaw.norm_reg]
  simp [LaunchLaw.X,LaunchLaw.Y,LaunchLaw.Z,sin_pi_div_four,cos_pi_div_four,base,e₃,
    LaunchLaw.coherent]
  have ha := b.ha
  ring_nf
  simp only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt ha.le]
  ring

theorem rate : b.p.r^2 * b.omegaSq = (5/6)*b.ν^2 := by
  rw [b.hr,Setup.rate,(Setup.prepared b.ha b.hx b.hy).1,Setup.gain,
    LaunchLaw.gain,mul_pow |b.p.g*b.p.b|,sq_abs,sq_sqrt (by norm_num),omegaSq,b.ell_sq]
  ring

theorem balance : b.w^2 = b.p.r^2*(b.omegaSq + b.p.k^2) := by
  rw [b.w_sq]
  have he := congrArg (fun x : ℝ => x^2) b.hk

  linarith [b.rate]

theorem q_norm : ‖b.q₀‖^2 = 4*b.C := by
  rw [q₀,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt (by norm_num),b.hx,base,
    ← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,sq_sqrt b.ha.le,
    EuclideanSpace.norm_sq_eq]
  simp [LaunchLaw.coherent,Fin.sum_univ_succ,Real.norm_eq_abs,C]
  linear_combination 2*b.α * sin_sq_add_cos_sq b.φ

theorem f_norm : ‖b.f‖^2 = b.α*sin b.φ^2 * b.omegaSq := by
  rw [f,b.link_rank,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,omegaSq]
  simp [q₀,b.hx,base,LaunchLaw.coherent]
  ring_nf
  simp only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt b.ha.le]
  ring

end Probe
end TriOctagon.EmptyLaunch
