module
public import TriOctagon.ReceiveError

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Probe
variable (b : Probe L)

def tA := 1 / b.ν
def tR := b.t π
def tF := b.t (2*π)
def ampR := 2*b.p.k*b.p.r^2/b.w^2

theorem order : 0 < b.tA ∧ b.tA < b.tR ∧ b.tR < b.tF := by
  have hn := b.hn
  have hw := b.wp
  have ho := (ReceivingEpisode.regime b.hf b.g_small).2.2.1
  refine ⟨one_div_pos.mpr hn,?_,?_⟩
  · rw [tA,tR,t,div_lt_div_iff₀ hn hw,one_mul,w]
    exact mul_lt_mul_of_pos_right ho hn
  · exact div_lt_div_of_pos_right (show π < 2*π by linarith [pi_pos]) hw

theorem middle : b.waveRef π = setLoad (b.ampR • b.f) := by
  rw [waveRef,sin_pi,zero_div,zero_smul,zero_add,cos_pi,map_smul,ampR]
  congr 1
  ring

theorem margin : (3/5)*b.Z < ‖b.ampR • b.f‖ := by
  have hz := b.zp
  have hw := b.wp
  have hk := b.p.hk
  have hr := b.p.rp
  have he : |ReceivingEpisode.Z (-cos (b.φ/2)) ReceivingEpisode.nRate
      ReceivingEpisode.rRate π| * b.Z = ‖b.ampR • b.f‖ := by
    rw [ReceivingEpisode.Z,cos_pi,neg_mul,mul_comm (cos _),← b.A_val,← b.r_val,
      neg_mul,neg_mul,abs_neg,abs_of_nonneg (by unfold A; norm_num; positivity)]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by unfold ampR; positivity),ampR,A]
    field_simp
    ring
  exact (mul_lt_mul_of_pos_right (ReceivingEpisode.reference b.hf).2 hz).trans_eq he

theorem external_error {s : ℝ} (hs : s ∈ Set.Icc 0 (2*π)) :
    ‖b.p.U (b.t s) - b.waveRef s‖ < b.Z/10 := by
  apply lt_of_le_of_lt _ (b.estimate hs)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2 (α:=Six)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem terminal : b.p.energy b.tF < b.C/100 := by
  have h := b.external_error (Set.right_mem_Icc.mpr (by positivity))
  have hz : b.waveRef (2*π) = 0 := by simp [waveRef]
  rw [hz,sub_zero] at h
  rw [tF,Setup.energy_eq]
  linarith [b.z_sq,pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]

theorem receive : b.C/4 < receiverStock (b.p.v b.tR) ∧
    carrierStock (b.p.v b.tR) < b.C/100 := by
  have ht : ‖b.p.U b.tR - setLoad (b.ampR • b.f)‖ < b.Z/10 := by
    rw [← b.middle]
    exact b.external_error ⟨pi_pos.le,by linarith [pi_pos]⟩
  let q := b.p.U b.tR
  let y := b.ampR • b.f
  have hz : load (q-setLoad y) = load (b.p.v b.tR) - y := by
    rw [map_sub]
    unfold q Setup.U
    rw [out_eq,map_sub,show load (setCore (core (b.p.v b.tR)) : Sample L) = 0 from rfl,
      sub_zero]; rfl
  have he : Dial.complement (q-setLoad y) = Dial.complement q := by
    rw [map_sub,show Dial.complement (setLoad y : Sample L) = 0 from sub_self _,sub_zero]
  have hh := Dial.norm_split (q-setLoad y)
  rw [hz,he] at hh
  have ha : ‖load (b.p.v b.tR)-y‖ < b.Z/10 := by
    apply lt_of_le_of_lt _ ht
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show b.p.U b.tR - setLoad (b.ampR • b.f) = q-setLoad y by rfl,hh]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hl : b.Z/2 < ‖load (b.p.v b.tR)‖ := by
    have ho := norm_sub_norm_le y (load (b.p.v b.tR))
    rw [norm_sub_rev] at ho
    have hb : (3/5)*b.Z < ‖y‖ := b.margin
    linarith
  have hZ := b.zp
  constructor
  · unfold receiverStock
    linarith [b.z_sq,pow_lt_pow_left₀ hl (by positivity) (by decide : (2:ℕ) ≠ 0)]
  have hc : ‖q‖^2 = ‖Dial.complement q‖^2 + ‖load (b.p.v b.tR)‖^2 := by
    have hx : load q = load (b.p.v b.tR) := by
      rw [map_sub,show load (setLoad y : Sample L) = y from rfl] at hz
      exact sub_left_injective hz
    rw [Dial.norm_split,hx]
  have hs : ‖q‖^2/2 = carrierStock (b.p.v b.tR) + receiverStock (b.p.v b.tR) :=
    stock_out _
  unfold receiverStock at hs
  have hq : ‖q-setLoad y‖ < b.Z/10 := ht
  linarith [b.z_sq,sq_nonneg ‖load (b.p.v b.tR)-y‖,
    pow_lt_pow_left₀ hq (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)]

theorem balance_out (s t : ℝ) :
    nativeStock (b.p.v t) - nativeStock (b.p.v s) = b.p.energy s - b.p.energy t := by
  have he := stocks (b.p.v s)
  have hf := stocks (b.p.v t)
  rw [Mild.conserved (free_group _) (port b.p.B b.p.D b.p.n b.p.k) b.p.runs] at he hf
  unfold Setup.energy
  linarith

/-- All observations are taken on the same uniquely defined exchange trajectory. -/
theorem recovery :
    let E := b.p.energy
    let H := fun t => nativeStock (b.p.v t)
    let R := fun t => receiverStock (b.p.v t)
    0 < b.tA ∧ b.tA < b.tR ∧ b.tR < b.tF ∧
    1053/4096*b.C < E b.tA ∧
    b.C/4 < R b.tR ∧ carrierStock (b.p.v b.tR) < b.C/100 ∧ E b.tF < b.C/100 ∧
    R b.tR / E b.tR ∈ Set.Ioc (25/26) 1 ∧
    R b.tF / R b.tR ∈ Set.Ico 0 (1/25) ∧
    (H b.tF - H b.tA) / E b.tA ∈ Set.Ioc (24/25) 1 ∧
    (H b.tF - H b.tR) / E b.tR ∈ Set.Ioc (24/25) 1 ∧
    6/25*b.C < H b.tF - H b.tR := by
  dsimp only
  have ha : 1053/4096*b.C < b.p.energy b.tA := b.access
  obtain ⟨hr,hc⟩ := b.receive
  have hf := b.terminal
  have hp := b.C_pos
  have hg : 0 ≤ b.p.energy b.tF := by rw [Setup.energy_eq]; positivity
  have hm : 0 ≤ carrierStock (b.p.v b.tR) := by unfold carrierStock; positivity
  have hd : 0 < receiverStock (b.p.v b.tR) := by linarith
  have ho : b.C/4 < b.p.energy b.tR := by unfold Setup.energy; linarith
  have hu : 0 < b.p.energy b.tR := by linarith
  have hz : receiverStock (b.p.v b.tF) ≤ b.p.energy b.tF :=
    le_add_of_nonneg_left (by unfold carrierStock; positivity)
  have hn (t : ℝ) (h : b.C/4 < b.p.energy t) :
      (nativeStock (b.p.v b.tF) - nativeStock (b.p.v t))/b.p.energy t ∈ Set.Ioc (24/25) 1 := by
    have hpos : 0 < b.p.energy t := by linarith
    rw [b.balance_out,Set.mem_Ioc,lt_div_iff₀ hpos,div_le_iff₀ hpos]
    constructor <;> linarith
  refine ⟨b.order.1,b.order.2.1,b.order.2.2,ha,hr,hc,hf,?_,?_,hn _ (by linarith),hn _ ho,?_⟩
  · rw [Set.mem_Ioc,lt_div_iff₀ hu,div_le_iff₀ hu,Setup.energy]
    constructor <;> linarith
  · refine ⟨div_nonneg (by unfold receiverStock; positivity) hd.le,?_⟩
    rw [div_lt_iff₀ hd]
    linarith
  rw [b.balance_out]
  linarith

end Probe
end TriOctagon.EmptyLaunch
