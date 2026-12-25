module
public import TriOctagon.AccessFlow
public import TriOctagon.TransferWindow

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

structure Dial (L : ℝ) [Fact (0 < L)] where
  p : Setup L
  ω : ℝ
  κ : ℝ
  ho : 0 < ω
  hk : 0 < κ
  speed : ω * κ = p.r * p.k

namespace Dial
variable (d : Dial L)


def t (s : ℝ) := s/(d.ω*d.κ)
def ref (s : ℝ) := (sin s/d.ω) • d.p.I (d.p.F 0) +
    (d.p.r/d.ω*(1-cos s)) • (setLoad (d.p.F 0) : Sample L)
def force (s : ℝ) := (sin s/d.ω) • d.p.injRate (d.p.F 0) -
    (d.p.r/d.ω*(1-cos s)) • (d.p.k • d.p.I (d.p.F 0))
def loss (s : ℝ) := (sin s/(d.ω^2*d.κ)) • d.p.W (d.p.F 0)
def top := d.p.gain * ‖d.p.x‖^2 / 2
def J := d.p.n^2 * d.p.gain^2 * ‖d.p.x‖^2 / (2*d.ω)
def a := d.p.c * d.p.d * ‖d.p.F 0‖ / d.ω^2

theorem ref_jet (s : ℝ) : d.p.LinearAt (d.ref s) (d.force s) := by
  have h := d.p.injection (d.p.F 0)
  have k := d.p.load_lin (d.p.F 0)
  have e := d.p.scaled h (sin s/d.ω)
  have f := d.p.scaled k (d.p.r/d.ω*(1-cos s))
  unfold Setup.LinearAt at e f ⊢
  unfold ref force Setup.injRate
  rw [map_add]
  have he := e.add f
  rw [smul_neg] at he
  convert he using 1
  abel

theorem ref_deriv (s : ℝ) : HasDerivAt d.ref
    ((d.ω*d.κ)⁻¹ • d.force s + (1/d.ω) • d.p.I (d.p.F 0) - d.loss s) s := by
  have hi := ((hasDerivAt_sin s).div_const d.ω).smul_const (d.p.I (d.p.F 0))
  have hj := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_cos s)).const_mul
    (d.p.r/d.ω)).smul_const (setLoad (d.p.F 0) : Sample L)
  have hw := d.ho
  have hk := d.hk
  have hr := d.p.rp
  convert hi.add hj using 1
  · rfl
  unfold force loss Setup.injRate
  rw [map_smul,show d.p.k = d.ω*d.κ/d.p.r from (eq_div_iff hr.ne').mpr
    (by rw [d.speed,mul_comm])]
  simp only [div_eq_mul_inv,smul_add,smul_sub,smul_smul]
  match_scalars <;> field_simp <;> ring

theorem yload (z : Two) : d.p.Y (setLoad z) = 0 := by
  change d.p.B.adjoint ((√2)⁻¹ • ((0:Field L)+0)) = 0
  rw [add_zero,smul_zero,map_zero]

theorem drive_bound (s : ℝ) :
    ‖deriv (fun s => d.p.F (d.t s)) s‖ ≤
      d.J/d.κ^2*‖d.p.Y (d.p.changeTime (d.κ/d.p.n) (d.ω*d.κ) s)‖ := by
  have ho := d.ho
  have hk := d.hk
  have hn := d.p.hn
  unfold t
  rw [(d.p.unit_deriv s (d.ω*d.κ)).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    Setup.changeTime,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (d.p.drift _) (by positivity)).trans_eq ?_
  unfold J Setup.gain
  field_simp

def path : TransferWindow.Path (Sample L) Two where
  V := d.p.changeTime (d.κ/d.p.n) (d.ω*d.κ)
  ref := d.ref
  L s := (d.ω*d.κ)⁻¹ • ((d.κ/d.p.n) • d.p.A (d.p.U (d.t s)))
  Lref s := (d.ω*d.κ)⁻¹ • d.force s
  propagation := d.loss
  F s := d.p.F (d.t s)
  B := (1/d.ω) • d.p.I.toLinearMap
  Y := d.p.Y.toLinearMap
  κ := d.κ
  u := d.p.r/d.ω
  y := d.p.r
  J := d.J
  M := d.top
  a := d.a
  hk := d.hk
  hu := div_nonneg d.p.rp.le d.ho.le
  hy := d.p.rp.le
  hj := by have := d.ho; unfold J; positivity
  hm := by have := d.p.gain_pos; unfold top; positivity
  ha := by have := d.p.hc; have hd := d.p.dp; unfold a; positivity
  empty := by simp [Setup.changeTime,d.p.start]
  init := by simp [ref]
  port z := by
    change ‖(1/d.ω) • d.p.I z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr d.ho),d.p.I_norm]
    exact le_of_eq (by ring)
  output := d.p.Y_norm
  strong s := by
    have hn := d.p.hn
    have hk := d.hk
    have ho := d.ho
    have e := d.p.change_deriv (d.κ/d.p.n) (d.ω*d.κ) s
    rw [show (d.κ/d.p.n*d.p.n)/(d.ω*d.κ)=1/d.ω by field_simp] at e
    exact e
  reference s := by
    have he := d.ref_deriv s
    simpa only [t,zero_div,LinearMap.smul_apply,coe_coe] using he
  regular := fun s => (d.p.unit_deriv s (d.ω*d.κ)).differentiableAt
  skew s _ := by
    unfold Setup.changeTime t
    rw [real_inner_smul_right,d.p.skew (d.p.scaled (d.p.actual _).1 _),mul_zero]
  pair s _ := by
    unfold Setup.changeTime t
    rw [← smul_sub,real_inner_smul_right,d.p.skew
      (d.p.diff_lin (d.p.scaled (d.p.actual _).1 _) (d.ref_jet s)),mul_zero]
  maximum s _ := by
    apply (LaunchLaw.size d.p.g d.p.b d.p.δ (d.p.X (d.t s))).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (d.p.ball _) _) d.p.gain_pos) (by norm_num)
  jacobian s _ := d.drive_bound s
  wave s _ := by
    have hk := d.hk
    unfold loss a
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < d.ω^2*d.κ by have := d.ho; positivity)]
    exact (mul_le_mul_of_nonneg_left (d.p.I_jet _).2.2 (by positivity)).trans_eq (by ring)

end Dial
end TriOctagon.EmptyLaunch
