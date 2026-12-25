module

public import TriOctagon.TowerRow
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Injectivity
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! SRG Origins §8.3, static diagnostic (29). The historical mixing
operator in (28) reads no zeta values. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TowerRow
open Filter Topology Splitting

def normalizer := Real.pi * Real.exp 1 * φ
def continuation (ω : ℝ) := (riemannZeta (argument ω)).re / normalizer
def cutoff := Ω * Real.exp (-(199/200)*Real.log φ)
def diagnostic (ω : ℝ) : Option ℝ :=
  if 1.01 < argument ω then some (continuation ω) else none

theorem normalizer_pos : 0 < normalizer := by
  have hp : 0 < φ := by linarith only [phi_bounds.1]
  unfold normalizer
  positivity

theorem exact_guard {ω : ℝ} (h : 0 < ω) : 1.01 < argument ω ↔ cutoff < ω := by
  have hΩ : 0 < Ω := by norm_num [Ω]
  rw [cutoff,← lt_div_iff₀' hΩ,← Real.log_lt_log_iff (Real.exp_pos _) (div_pos h hΩ),
    Real.log_exp,← lt_div_iff₀ log_bounds.1,argument]
  constructor <;> intro h <;> linarith

theorem missed : lo < cutoff ∧ cutoff < Ω ∧ 1 < argument cutoff ∧ diagnostic cutoff = none := by
  have hc : 0 < cutoff := mul_pos (by norm_num [Ω]) (Real.exp_pos _)
  have hΩ : Ω = Ω * φ^0 := by simp
  have hu : cutoff < Ω := (exact_guard (by norm_num [Ω])).mp (hΩ.symm ▸ boundary.2 0)
  have he : argument cutoff = 1.01 := by
    rw [argument,cutoff,mul_div_cancel_left₀ _ (by norm_num [Ω]),Real.log_exp,
      mul_div_cancel_right₀ _ log_bounds.1.ne']
    norm_num
  have ha : 1 < argument cutoff := by linarith
  exact ⟨(domain hc).mp ha,hu,ha,by simp [diagnostic,he]⟩

theorem positive {ω : ℝ} (h : 0 < ω) (hw : lo < ω) : 0 < continuation ω :=
  div_pos (riemannZeta_re_pos_of_one_lt ((domain h).mpr hw)) normalizer_pos

theorem band_readout (n : ℕ) :
    diagnostic (Ω * φ^n) = some ((riemannZeta ((2*(n:ℝ)+3 : ℝ) : ℂ)).re / normalizer) := by
  rw [diagnostic,ite_eq_left (boundary.2 n),continuation,band]

theorem pole :
    Tendsto (fun s : ℂ => (s-(argument lo:ℂ)) * riemannZeta s / normalizer)
      (𝓝[≠] (argument lo:ℂ)) (𝓝 (1/(normalizer:ℂ))) := by
  rw [boundary.1,Complex.ofReal_one]
  exact riemannZeta_residue_one.div_const _

theorem below :
    let ω := Ω / φ^2
    argument ω = -1 ∧ diagnostic ω = none ∧
      continuation ω = -1/(12*normalizer) ∧ continuation ω < 0 := by
  have hp : 0 < φ := by linarith only [phi_bounds.1]
  have hf : argument (Ω / φ^2) = -1 := by
    rw [argument,show Ω/φ^2/Ω = (φ^2)⁻¹ by
      have hΩ : 0 < Ω := by norm_num [Ω]
      field_simp,Real.log_inv,Real.log_pow]
    field_simp [log_bounds.1.ne']
    ring
  have hz : riemannZeta (-1) = -1/12 := by
    have v := riemannZeta_neg_nat_eq_bernoulli' 1
    norm_num at v ⊢
    exact v
  dsimp only
  refine ⟨hf,by norm_num [diagnostic,hf],?_,?_⟩
  · rw [continuation,hf,Complex.ofReal_neg,Complex.ofReal_one,hz]
    norm_num
    ring
  · rw [continuation,hf,Complex.ofReal_neg,Complex.ofReal_one,hz]
    exact div_neg_of_neg_of_pos (by norm_num) normalizer_pos

theorem static_limit :
    Tendsto (fun n : ℕ => continuation (Ω * φ^n)) atTop (𝓝 (1/normalizer)) := by
  have hl : Tendsto (fun x : ℝ => LSeries 1 x) atTop (𝓝 1) := by
    simpa using (LSeries.tendsto_atTop (f:=1) (by rw [LSeries.abscissaOfAbsConv_one]; simpa using EReal.coe_lt_top 1))
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+3) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hz : Tendsto (fun n : ℕ => riemannZeta (argument (Ω * φ^n))) atTop (𝓝 1) := by
    apply (hl.comp ht).congr'
    filter_upwards with n
    rw [band,Function.comp_apply,LSeries_one_eq_riemannZeta]
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hz).div_const _

end TriOctagon.TowerRow
