module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TriOctagon.Native

/-! Radial truncation in the energy space. Only the vector field used to construct
a solution is truncated. Conservation subsequently removes the truncation. -/
@[expose] public section
namespace TriOctagon.EnergyFlow
open Set Metric
open scoped RealInnerProductSpace NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : ℝ}

def cap (R : ℝ) (x : E) := (R / max R ‖x‖) • x
theorem cap_eq {x : E} (hr : 0 < R) (hx : ‖x‖ ≤ R) : cap R x = x := by
  rw [cap, max_eq_left hx,div_self hr.ne',one_smul]
theorem cap_norm (hr : 0 < R) (x : E) : ‖cap R x‖ ≤ R := by
  have h : 0 < max R ‖x‖ := lt_max_of_lt_left hr
  rw [cap,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr h),div_mul_eq_mul_div,div_le_iff₀ h]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

theorem cap_bound (hr : 0 < R) (x y : E) : ‖cap R x - cap R y‖ ≤ 2*‖x-y‖ := by
  let a := max R ‖x‖
  let b := max R ‖y‖
  have ha : R ≤ a := le_max_left _ _
  have hb : R ≤ b := le_max_left _ _
  have hxa : ‖x‖ ≤ a := le_max_right _ _
  have hyb : ‖y‖ ≤ b := le_max_right _ _
  have hd : |b-a| ≤ ‖x-y‖ := by
    have hn := norm_sub_norm_le x y
    have hk := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at hk
    have hw := norm_nonneg (x-y)
    rw [abs_le]
    constructor
    · suffices a ≤ ‖x-y‖ + b by linarith
      exact max_le (by linarith) (by linarith)
    · suffices b ≤ ‖x-y‖ + a by linarith
      exact max_le (by linarith) (by linarith)
  have pa := hr.trans_le ha
  have pb := hr.trans_le hb
  have ht : R/a ≤ 1 := (div_le_one pa).mpr ha
  have hm : 0 < R/a := div_pos hr pa
  have eq : cap R x - cap R y = (R/a) • (x-y) + ((R/a) * ((b-a)/b)) • y := by
    have he : R/a*((b-a)/b) = R/a-R/b := by field_simp
    rw [he,smul_sub,sub_smul]
    change (R/a) • x - (R/b) • y = _
    abel
  have hj : |(b-a)/b| * ‖y‖ ≤ ‖x-y‖ := by
    rw [abs_div,abs_of_pos pb]
    apply le_trans (mul_le_mul_of_nonneg_left hyb (div_nonneg (abs_nonneg _) pb.le))
    rwa [div_mul_cancel₀ _ pb.ne']
  rw [eq,two_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_pos hm,mul_assoc]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht)
    ((mul_le_of_le_one_left (by positivity) ht).trans hj)

structure Law (F : ℝ → E → E) : Prop where
  time : ∀ x, Continuous (fun t => F t x)
  work : ∀ t x, ⟪x,F t x⟫ = 0
  localBounds : ∀ r : ℝ, 0 < r → ∃ K L : ℝ≥0, ∀ t : ℝ,
    LipschitzOnWith K (F t) {x | ‖x‖ ≤ r} ∧ ∀ x, ‖x‖ ≤ r → ‖F t x‖ ≤ L

variable {F : ℝ → E → E}
def cut (F : ℝ → E → E) (r : ℝ) (t : ℝ) (x : E) := F t (cap r x)

theorem truncation (h : Law F) (hr : 0 < R) :
    ∃ K L : ℝ≥0, ∀ t, LipschitzWith K (cut F R t) ∧ ∀ x, ‖cut F R t x‖ ≤ L := by
  obtain ⟨K,L,H⟩ := h.localBounds R hr
  refine ⟨K*2,L,fun t => ⟨lipschitzWith_iff_dist_le_mul.mpr ?_,fun x => (H t).2 _ (cap_norm hr x)⟩⟩
  intro x y
  apply ((H t).1.dist_le_mul (cap R x) (cap_norm hr x) (cap R y) (cap_norm hr y)).trans
  simp only [dist_eq_norm,NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cap_bound hr x y) K.coe_nonneg

theorem zero_work (h : Law F) (hr : 0 < R) (t : ℝ) (x : E) : ⟪x,cut F R t x⟫ = 0 := by
  have e := h.work t (cap R x)
  conv_lhs at e => lhs; unfold cap
  rw [real_inner_smul_left] at e
  exact (mul_eq_zero.mp e).resolve_left (div_pos hr (lt_max_of_lt_left hr)).ne'

end
end TriOctagon.EnergyFlow
