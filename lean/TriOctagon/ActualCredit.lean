module
public import TriOctagon.TransferStock
public import TriOctagon.LaunchDebit

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

open Concentration
namespace Dial
variable (d : Dial L)

open Filter Topology Set
def depth := d.p.r^2/d.ω * ‖d.p.F 0‖^2
def crit := TransferWindow.critical d.path d.depth
def whenPay := d.t TransferWindow.witnessAngle
def creditScale := d.p.n^2*d.depth/d.κ

theorem at_ref :
    ⟪d.path.F 0,d.path.Y (d.path.ref TransferWindow.witnessAngle)⟫ = -d.depth := by
  change ⟪d.p.F (d.t 0),d.p.Y (d.ref TransferWindow.witnessAngle)⟫ = _
  rw [t,zero_div,ref,map_add,map_smul,map_smul,d.yload,smul_zero,add_zero,d.p.YI,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    TransferWindow.witnessAngle,show 3*π/2=π/2+π by ring,sin_add_pi,sin_pi_div_two,depth]
  ring

theorem payment_bound (hf : 0 < ‖d.p.F 0‖) (hk : d.crit ≤ d.κ) :
    d.p.pay d.whenPay ≤ -d.creditScale/2 := by
  have hK := d.hk
  have hn := d.p.hn
  have ho := d.ho
  have hr := d.p.rp
  have hD : 0 < d.depth := by unfold depth; positivity
  have he := TransferWindow.credit d.path hD hk d.at_ref
  change ⟪d.p.F d.whenPay,d.p.Y ((d.κ/d.p.n) • d.p.U d.whenPay)⟫ ≤ -d.depth/2 at he
  rw [map_smul,real_inner_smul_right] at he
  rw [d.p.payment,Setup.y,creditScale]
  have h := mul_le_mul_of_nonneg_left he (show 0 ≤ d.p.n^2/d.κ by positivity)
  convert h using 1 <;> field_simp

theorem credit (hf : 0 < ‖d.p.F 0‖) (hk : d.crit ≤ d.κ) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), s < d.whenPay/4 ∧
       0 < d.p.pay s ∧ 0 < receiverStock (d.p.v s) ∧ 0 < d.p.received s) ∧
    d.p.pay d.whenPay ≤ -d.creditScale/2 ∧ 0 < d.creditScale ∧
    ∃ ρ ∈ Ioo 0 (d.whenPay/4),
      (∀ s ∈ Icc (d.whenPay-ρ) (d.whenPay+ρ), d.p.pay s ≤ -d.creditScale/4) ∧
      d.creditScale*ρ/2 ≤ nativeStock (d.p.v (d.whenPay+ρ)) - nativeStock (d.p.v (d.whenPay-ρ)) := by
  have hr := d.p.rp
  have ho := d.ho
  have hn := d.p.hn
  have hK := d.hk
  have hc : 0 < d.creditScale := by unfold creditScale depth; positivity
  have ht : 0 < d.whenPay := by unfold whenPay t TransferWindow.witnessAngle; positivity
  have ha : Continuous d.p.pay := by
    have hv := d.p.runs.1
    unfold Setup.pay debit
    fun_prop
  have he := d.payment_bound hf hk
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), s < d.whenPay/4 :=
    (gt_mem_nhds (by positivity : 0 < d.whenPay/4) : ∀ᶠ s in 𝓝 (0:ℝ), s < d.whenPay/4).filter_mono
      nhdsWithin_le_nhds
  exact ⟨hs.and (d.p.early hf),he,hc,NativeCredit.credit ht hc ha.continuousAt he
    (fun s => (work_derivative d.p.runs s).1)⟩

end Dial
end TriOctagon.EmptyLaunch
