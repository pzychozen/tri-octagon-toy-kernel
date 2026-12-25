module

public import TriOctagon.LaunchLaw

/-! The derivative input used in the finite-time access argument. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LaunchControl
open PeriodicExchange Real LaunchLaw

abbrev Port := Six →L[ℝ] Six →L[ℝ] Two

def kick (D : Port) (η α : ℝ) (x : Six) (y : Two) :=
  (-(η/(2*α))) • (jac D x).adjoint y

theorem actual {x : ℝ → Six} {t : ℝ} {η α κ σ δ : ℝ}
    (y : Two) (h : HasDerivAt x (kick (registration κ σ δ) η α (x t) y) t)
    (hη : 0 ≤ η) (hα : 0 < α) {R : ℝ} (hR : ‖x t‖ ≤ R) :
    ‖deriv (fun s => registration κ σ δ (x s) (x s)) t‖ ≤
      η/(2*α) * (gain κ σ)^2 * R^2 * ‖y‖ := by
  have e := ((drive_deriv (registration κ σ δ) _).comp_hasDerivAt t h).deriv
  simp only [Function.comp_def] at e
  rw [e]
  exact feedback_rate κ σ δ _ y hη hα hR

/-- s = νt, U in units A/ν, injected drive change in units A. -/
theorem rescaled {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : Two →L[ℝ] H) {x : ℝ → Six} (y : Two)
    {t η α κ σ δ R ν m A : ℝ} (hη : 0 ≤ η) (hα : 0 < α) (hA : 0 < A)
    (hν : 0 < ν) (hm : 0 ≤ m)
    (hx : HasDerivAt x (kick (registration κ σ δ) η α (x (t/ν)) y) (t/ν))
    (hR : ‖x (t/ν)‖ ≤ R) (hB : ‖B‖ ≤ √m) (U : H)
    (hy : ‖y‖ ≤ √m*(A/ν)*‖U‖)
    (hn : ν^2 = η^2*m*(gain κ σ)^2*R^2/(2*α)) :
    let D := registration κ σ δ
    let d := fun s => (η/A) • B (D (x (s/ν)) (x (s/ν)) - D (x 0) (x 0))
    ‖deriv d t‖ ≤ ‖U‖ := by
  let D := registration κ σ δ
  let F := fun s => D (x s) (x s)
  have hf : HasDerivAt F (deriv F (t/ν)) (t/ν) :=
    ((drive_deriv D _).comp_hasDerivAt (t/ν) hx).differentiableAt.hasDerivAt
  have hq := hf.scomp t ((hasDerivAt_id' t).div_const ν)
  have hb := B.hasFDerivAt.comp_hasDerivAt t (hq.sub_const (F 0))
  have hh := hb.const_smul (η/A)
  change ‖deriv ((η/A) • (fun s => B (F (s/ν) - F 0))) t‖ ≤ ‖U‖
  have eq := hh.deriv
  simp only [Function.comp_def] at eq
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h₁ : ‖deriv F (t/ν)‖ ≤ η/(2*α)*(gain κ σ)^2 * R^2 * (√m*(A/ν)*‖U‖) :=
    (actual y hx hη hα hR).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (by positivity)) ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hB (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (by positivity) (by positivity)) (by positivity)) ?_
  have e : η^2*m*gain κ σ^2*R^2 = ν^2*(2*α) := ((eq_div_iff (by positivity)).mp hn).symm
  apply le_of_eq
  field_simp
  linear_combination ‖U‖ * e + η^2 * gain κ σ^2 * R^2 * ‖U‖ * (sq_sqrt hm)

theorem access {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Access.Window E) (out : ℝ → ℝ) {φ α κ σ ν m η : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (hm : 0 ≤ m) (hφ : 0 < φ) (hp : φ < π/12)
    (hr : ν^2 = η^2*m*(gain κ σ)^2*‖coherent φ‖^2/(2*α))
    (hs : ∀ s, out (s/ν) =
      (η*√m*‖registration κ σ (π/4) (coherent φ) (coherent φ)‖)^2 /
      (2*ν^2)*‖w.U s‖^2) :
    let C := α*(1-cos φ)
    0 < C/4 ∧ C/4 < 1053/4096*C ∧ 1053/4096*C < out (1/ν) := by
  rw [gain,mul_pow |κ*σ|,sq_abs,sq_sqrt (by norm_num),radius] at hr
  apply Access.access w out hν hα hφ hp (forcing κ σ φ η hm) _ hs
  rw [hr]
  ring

end TriOctagon.LaunchControl
