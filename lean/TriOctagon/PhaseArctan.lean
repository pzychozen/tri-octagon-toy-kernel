module

public import TriOctagon.AngleRatio
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Passing from the small complex normalized quotient to the signed
angle. The logarithms use the branch extending the real arctangent. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Filter Topology AngularWindow

theorem arctan_holomorphic {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ Complex.arctan z := by
  have h₁ : 1 + z * Complex.I ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by simpa)
  have h₂ : 1 - z * Complex.I ∈ Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa)
  have h : DifferentiableAt ℂ (fun t : ℂ => t * Complex.I) z :=
    differentiableAt_id.mul_const _
  have he : DifferentiableAt ℂ (fun t : ℂ => -Complex.I / 2 *
      (Complex.log (1+t*Complex.I) + -Complex.log (1-t*Complex.I))) z :=
    ((((differentiableAt_const _).add h).clog h₁).add
      (((differentiableAt_const _).sub h).clog h₂).neg).const_mul _
  apply he.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with t ht
  change ‖t‖ < 1 at ht
  rw [Complex.arctan,Complex.hasSum_arctan_aux ht]

theorem arctan_uniform : UniformContinuousOn Complex.arctan (Metric.closedBall 0 (3/4)) := by
  apply IsCompact.uniformContinuousOn_of_continuous (isCompact_closedBall _ _)
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (arctan_holomorphic (by linarith : ‖z‖ < 1)).continuousAt.continuousWithinAt

variable {P : Type} (A : Family P)

theorem ratio_small (hm : A.M ≤ 1/8) (j : ℕ) {p : P} (hp : p ∈ A.domain) :
    ‖A.n j p/A.d j p‖ ≤ 3/4 ∧ ‖A.N p/A.D p‖ ≤ 3/4 := by
  obtain ⟨hn,hd⟩ := A.initial p hp
  have he := small_error A j
  have hM : A.M*A.q^j ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right hm (pow_nonneg A.pos j)).trans
      (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ A.pos A.small.le))
  obtain ⟨hD,hp'⟩ := denominator hd ((A.divisor j p hp).trans he)
  have h := (norm_sub_norm_le (A.n j p) (A.N p)).trans ((A.numerator j p hp).trans hM)
  rw [norm_div,norm_div,div_le_iff₀ (by linarith : 0 < ‖A.d j p‖),
    div_le_iff₀ (by linarith : 0 < ‖A.D p‖)]
  constructor <;> linarith

theorem uniform_angle (hm : A.M ≤ 1/8) :
    TendstoUniformlyOn (fun j p => Complex.arctan (A.n j p / A.d j p))
      (fun p => Complex.arctan (A.N p / A.D p)) atTop A.domain := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp arctan_uniform ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (uniform A) δ hδ] with j hj p hp
  obtain ⟨h₁,h₂⟩ := ratio_small A hm j hp
  exact hu _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using h₂)
    _ (by simpa only [Metric.mem_closedBall,dist_zero_right] using h₁) (hj p hp)

end TriOctagon.PhaseResponse
