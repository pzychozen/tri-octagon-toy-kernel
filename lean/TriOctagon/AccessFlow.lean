module
public import TriOctagon.LaunchFlow

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Setup
variable (p : Setup L)

def injRate (z : Two) := p.W z + p.k • setLoad (p.r^2 • z)

theorem inj_bound (z : Two) : ‖p.injRate z‖^2 ≤
    (p.c^2 * p.d^2 + p.k^2 * p.r^4) * ‖z‖^2 := by
  have he (w : Two) : ‖(setLoad w : Sample L)‖^2 = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq,work_load]
    exact real_inner_self_eq_norm_sq w
  rw [injRate,norm_add_sq_real,real_inner_smul_right,work_load,(p.I_jet z).2.1,
    inner_zero_left,norm_smul,mul_pow,he,norm_smul,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs]
  have hb := pow_le_pow_left₀ (norm_nonneg _) (p.I_jet z).2.2 2
  linarith

def changeTime (u w : ℝ) (s : ℝ) := u • p.U (s/w)
theorem change_deriv (u w s : ℝ) :
    HasDerivAt (p.changeTime u w)
      (w⁻¹ • (u • p.A (p.U (s/w))) + ((u*p.n)/w) • p.I (p.F (s/w))) s := by
  have ht := ((p.actual (s/w)).2.scomp s ((hasDerivAt_id' s).div_const w)).const_smul u
  change HasDerivAt (p.changeTime u w) (u • ((1/w) •
    (p.A (p.U (s/w)) + p.n • p.I (p.F (s/w))))) s at ht
  convert ht using 1
  simp only [div_eq_mul_inv]
  module

def energy (s : ℝ) := carrierStock (p.v s) + receiverStock (p.v s)
theorem energy_eq (s : ℝ) : p.energy s = ‖p.U s‖^2/2 := (stock_out _).symm

theorem unit_deriv (s w : ℝ) :
    HasDerivAt (fun t => p.F (t/w)) ((1/w) • deriv p.F (s/w)) s :=
  (p.regular _).hasDerivAt.scomp s ((hasDerivAt_id' s).div_const w)

def gain := LaunchLaw.gain p.g p.b
omit [Fact (0 < L)] in
theorem gain_pos : 0 ≤ p.gain := by unfold gain LaunchLaw.gain; positivity

def rate := p.n^2*p.r^2*p.gain^2*‖p.x‖^2/2
def size := p.n*p.r*‖p.F 0‖

theorem access_amp {ν : ℝ} (hn : 0 < ν) (ha : 0 < p.size)
    (hr : ν^2 = p.rate) (hs : p.c^2*p.d^2 + p.k^2*p.r^4 ≤ ν^2*p.r^2/4) :
    9/16 < ‖p.changeTime (ν/p.size) ν 1‖ := by
  let q := p.n/p.size
  let b := q • p.I (p.F 0)
  let l := q • p.injRate (p.F 0)
  let T := p.changeTime (ν/p.size) ν
  let d (s : ℝ) := q • p.I (p.F (s/ν) - p.F 0)
  have hq : 0 < q := div_pos p.hn ha
  have hu : ‖b‖ = 1 := by
    unfold b
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq,p.I_norm,
      show q=p.n/p.size from rfl,div_mul_eq_mul_div,← mul_assoc]
    exact div_self ha.ne'
  have hl : ‖ν⁻¹ • l‖ ≤ 1/2 := by
    have h₁ : ‖l‖^2 ≤ ν^2/4 := by
      unfold l
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      apply (mul_le_mul_of_nonneg_left ((p.inj_bound _).trans
        (mul_le_mul_of_nonneg_right hs (sq_nonneg _))) (sq_nonneg q)).trans_eq
      unfold b at hu
      rw [norm_smul,p.I_norm,Real.norm_eq_abs,abs_of_pos hq] at hu
      linear_combination ν^2/4 * congrArg (fun a : ℝ => a^2) hu
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,inv_mul_le_iff₀ (by positivity)]
    linarith
  have hd (s : ℝ) : HasDerivAt d (q • p.I ((1/ν) • deriv p.F (s/ν))) s :=
    (p.I.hasFDerivAt.comp_hasDerivAt s ((p.unit_deriv s ν).sub_const (p.F 0))).const_smul q
  let A (s : ℝ) := ν⁻¹ • ((ν/p.size) • p.A (p.U (s/ν)))
  have hj (s : ℝ) : p.LinearAt (T s) ((ν/p.size) • p.A (p.U (s/ν))) :=
    p.scaled (p.actual _).1 _
  have hb : p.LinearAt b l := p.scaled (p.injection _) q
  refine Access.amplitude {
    U := T, d := d, L := A, b := b, l := ν⁻¹ • l, unit := hu, rate := hl
    empty := by simp [T,changeTime,p.start]
    initial := by simp [d]
    regular := fun s => (hd s).differentiableAt
    skew := fun s _ => by unfold A; rw [real_inner_smul_right,p.skew (hj s),mul_zero]
    skew_ref := fun s _ => ?_
    strong := fun s => ?_
    drift := fun s _ => ?_ }
  · have ht := p.change_deriv (ν/p.size) ν s
    rw [show (ν/p.size*p.n)/ν = q by unfold q; field_simp] at ht
    unfold b d A
    rw [map_sub,smul_sub]
    convert ht using 1
    abel
  · rw [(hd s).deriv,norm_smul,Real.norm_eq_abs,abs_of_pos hq,p.I_norm,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (p.drift _) (by positivity)) p.rp.le) hq.le).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.Y_norm _) (by have := p.hn; positivity))
        (by positivity)) p.rp.le) hq.le).trans_eq
    unfold T changeTime q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
    unfold rate gain at hr
    field_simp
    linarith [congrArg (fun b => b * ‖p.U (s/ν)‖) hr]
  · unfold A
    rw [smul_comm s ν⁻¹,← smul_sub,real_inner_smul_right,
      p.skew (p.diff_lin (hj s) (p.scaled hb s)),mul_zero]

variable {p}
theorem prepared {φ α : ℝ} (hα : 0 < α)
    (hx : p.x = √α • LaunchLaw.coherent φ) (hy : p.δ = π/4) :
    ‖p.x‖^2 = α*3 ∧ ‖p.F 0‖^2 = α^2*(10*(p.g*p.b)^2*sin φ^2/7) := by
  have he : p.X 0 = p.x := by rw [X,initial]; rfl
  rw [F,he,hx,D,hy,map_smul,map_smul,smul_apply]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (sqrt_pos.mpr hα),
    mul_pow,sq_sqrt hα.le,LaunchLaw.power,LaunchLaw.radius]
  exact ⟨trivial,by ring⟩

theorem access {φ α ν : ℝ} (hα : 0 < α) (hφ : 0 < φ) (hπ : φ < π/12)
    (hx : p.x = √α • LaunchLaw.coherent φ) (hy : p.δ = π/4)
    (hn : 0 < ν) (hr : ν^2 = p.rate)
    (hs : p.c^2*p.d^2 + p.k^2*p.r^4 ≤ ν^2*p.r^2/4) :
    let C := α*(1-cos φ)
    0 < C/4 ∧ C/4 < 1053/4096*C ∧ 1053/4096*C < p.energy (1/ν) := by
  obtain ⟨hX,hF⟩ := prepared hα hx hy
  have he : p.size^2 / (2*ν^2) = (5/12)*(1+cos φ)*(α*(1-cos φ)) := by
    apply Access.factor (η:=p.n*α) (G:=p.g*p.b) (m:=p.r^2) hn hα
    · rw [size,mul_pow,mul_pow,hF]; ring
    · rw [hr,rate,hX,gain,LaunchLaw.gain,mul_pow |p.g*p.b|,sq_abs,sq_sqrt (by norm_num)]
      field_simp
  obtain ⟨hl,hu⟩ := Episode.cos_bound hφ hπ
  have hc := mul_pos hα (sub_pos.mpr hu)
  have ha : 13/16 < 5/12*(1+cos φ) := by linarith
  have hp : 0 < p.size := by
    have hg : 0 ≤ p.size := mul_nonneg (mul_nonneg p.hn.le p.rp.le) (norm_nonneg _)
    by_contra! hz
    rw [le_antisymm hz hg,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at he
    linarith [mul_pos (show 0 < 5/12*(1+cos φ) by linarith) hc]
  have hm := p.access_amp hn hp hr hs
  have hu' : (9/16:ℝ)^2 < ‖p.changeTime (ν/p.size) ν 1‖^2 := by nlinarith
  have he' : p.energy (1/ν) = p.size^2 / (2*ν^2) * ‖p.changeTime (ν/p.size) ν 1‖^2 := by
    rw [energy_eq,changeTime,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    field_simp
  refine ⟨by linarith,by linarith,?_⟩
  rw [he',he]
  linarith [mul_lt_mul_of_pos_right ha hc,mul_lt_mul_of_pos_left hu'
    (mul_pos (show 0 < 5/12*(1+cos φ) by linarith) hc)]

end Setup
end TriOctagon.EmptyLaunch
