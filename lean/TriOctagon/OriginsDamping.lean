module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! SRG Origins §§5.3a–5.4. Positive damping and argument reversal.
G is the closed form at a nonzero cutoff. Lean's totalized value at zero
is never used to assign the infinite series a value. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real

def G (t : ℝ) := 1/(exp t-1)
def S (t : ℝ) := exp t/(exp t-1)^2

variable {t : ℝ}

theorem regular (h : t ≠ 0) : exp t - 1 ≠ 0 :=
  sub_ne_zero.mpr (mt (fun he => Real.exp_injective (he.trans Real.exp_zero.symm)) h)

theorem damping (h : 0 < t) : ‖exp (-t)‖ < 1 := by
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_lt_one_iff]
  exact neg_neg_of_pos h

theorem geometric (h : 0 < t) :
    HasSum (fun n : ℕ => exp (-t)^(n+1)) (G t) := by
  have e : exp (-t)*(1-exp (-t))⁻¹ = G t := by
    have he := regular h.ne'
    have hh : exp t ≠ 0 := (exp_pos _).ne'
    rw [G,exp_neg,show 1-(exp t)⁻¹ = (exp t-1)/exp t by field_simp]
    field_simp
  rw [← e]
  simpa only [pow_succ',mul_assoc] using
    (hasSum_geometric_of_norm_lt_one (damping h)).mul_left (exp (-t))

theorem weighted (h : 0 < t) :
    HasSum (fun n : ℕ => (n:ℝ) * exp (-t)^n) (S t) := by
  have e : exp (-t)/(1-exp (-t))^2 = S t := by
    have he := regular h.ne'
    have hh : exp t ≠ 0 := (exp_pos _).ne'
    rw [S,exp_neg,show 1-(exp t)⁻¹ = (exp t-1)/exp t by field_simp]
    field_simp
  rw [← e]
  exact hasSum_coe_mul_geometric_of_norm_lt_one (damping h)

theorem reversed_diverges (h : t < 0) :
    ¬ Summable (fun n : ℕ => exp (-t)^(n+1)) := by
  intro hs
  have hm : 1 < exp (-t) := Real.one_lt_exp_iff.mpr (by linarith)
  exact not_lt_of_ge (ge_of_tendsto hs.tendsto_atTop_zero
    (Eventually.of_forall fun n => one_le_pow₀ hm.le)) zero_lt_one

theorem generator_derivative (h : t ≠ 0) : HasDerivAt G (-S t) t := by
  have hd := ((Real.hasDerivAt_exp t).sub_const 1).inv (regular h)
  unfold G S
  simp only [one_div,neg_div] at hd ⊢
  exact hd

theorem signs (h : 0 < t) :
    0 < S t ∧ deriv G t = -S t ∧ deriv G t < 0 := by
  have hp : 0 < S t := div_pos (exp_pos _) (sq_pos_of_ne_zero (regular h.ne'))
  rw [(generator_derivative h.ne').deriv]
  exact ⟨hp,rfl,neg_neg_of_pos hp⟩

theorem reversed (h : t ≠ 0) :
    G (-t) = -1-G t ∧ G (-t)+1/2 = -(G t+1/2) ∧ S (-t) = S t := by
  have ht : exp t ≠ 0 := (exp_pos _).ne'
  have he := regular h
  have h₀ : exp (-t)-1 = -(exp t-1)/exp t := by rw [exp_neg]; field_simp; ring
  unfold G S
  rw [h₀,exp_neg]
  constructor
  · field_simp; ring
  constructor
  · field_simp; ring
  · field_simp

theorem reversal_chain (h : t ≠ 0) :
    deriv G (-t) = deriv G t ∧ deriv (fun s => G (-s)) t = -deriv G t := by
  have hd : HasDerivAt (fun s => G (-s)) (-S (-t)*(-1)) t :=
    (generator_derivative (neg_ne_zero.mpr h)).comp t (hasDerivAt_id' t).neg
  rw [hd.deriv,(generator_derivative (neg_ne_zero.mpr h)).deriv,
    (generator_derivative h).deriv,(reversed h).2.2]
  simp

end TriOctagon.OriginsProbe
