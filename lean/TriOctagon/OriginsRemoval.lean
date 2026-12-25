module

public import TriOctagon.OriginsDamping
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Equations (21d) and (21i). Factor the actual exponential into its
first six divided differences and an analytic remainder. This licenses
differentiating the remainder independently of any big-O notation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real

def tail (n : ℕ) : ℝ → ℝ := (Function.swap dslope 0)^[n] exp

theorem successor (n : ℕ) : tail (n+1) = dslope (tail n) 0 :=
  Function.iterate_succ_apply' _ n _

theorem tail_analytic (n : ℕ) (x : ℝ) : AnalyticAt ℝ (tail n) x := by
  induction n with
  | zero => exact analyticAt_rexp
  | succ n ih => rw [successor]; exact ih.dslope 0

theorem coefficient (n : ℕ) : tail n 0 = 1 / (n.factorial : ℝ) := by
  have hf : AnalyticAt ℝ exp 0 := analyticAt_rexp
  rw [tail,← (hf.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1,
    ← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,
    FormalMultilinearSeries.coeff_ofScalars,zero_add,
    iteratedDeriv_eq_iterate,Real.iter_deriv_exp,Real.exp_zero]

theorem extract (n : ℕ) (t : ℝ) :
    tail n t = 1/(n.factorial:ℝ) + t * tail (n+1) t := by
  rw [← coefficient,successor]
  have h : t * dslope (tail n) 0 t = tail n t - tail n 0 := by
    simpa using sub_smul_dslope (tail n) 0 t
  rw [h]
  ring

theorem divided (t : ℝ) : exp t - 1 = t * tail 1 t := by
  simpa [show tail 0 = exp from rfl,Nat.factorial] using
    (sub_eq_iff_eq_add'.mpr (extract 0 t))

theorem live (t : ℝ) : tail 1 t ≠ 0 := by
  by_cases ht : t = 0
  · rw [ht,coefficient]
    norm_num
  exact right_ne_zero_of_mul (divided t ▸ regular ht : t * tail 1 t ≠ 0)

theorem sixth (t : ℝ) :
    tail 1 t = 1 + t/2 + t^2/6 + t^3/24 + t^4/120 + t^5/720 + t^6 * tail 7 t := by
  rw [extract 1,extract 2,extract 3,extract 4,extract 5,extract 6]
  norm_num [Nat.factorial]
  ring

def polynomial (t : ℝ) := 1-t/2+t^2/12-t^4/720
def remainder (t : ℝ) :=
  (1/4320 - t/17280 + t^2/86400 + t^3/518400 - polynomial t*tail 7 t) / tail 1 t

theorem analytic_remainder (t : ℝ) : AnalyticAt ℝ remainder t := by
  unfold remainder
  apply AnalyticAt.div _ (tail_analytic 1 t) (live t)
  have h := tail_analytic 7 t
  unfold polynomial
  fun_prop

theorem reciprocal (t : ℝ) :
    1/tail 1 t = polynomial t + t^6*remainder t := by
  unfold remainder polynomial
  field_simp [live t]
  rw [sixth]
  ring

def R (t : ℝ) := t/12 - t^3/720 + t^5*remainder t

theorem analytic_R (t : ℝ) : AnalyticAt ℝ R t := by
  have h := analytic_remainder t
  unfold R
  fun_prop

theorem regular_part {t : ℝ} (ht : t ≠ 0) : R t = G t - 1/t + 1/2 := by
  rw [G,divided,show 1/(t*tail 1 t) = (1/tail 1 t) / t by ring,reciprocal,R,polynomial]
  field_simp
  ring

theorem regular_zero : R 0 = 0 := by norm_num [R]

theorem regular_odd (t : ℝ) : R (-t) = -R t := by
  by_cases ht : t = 0
  · simp [ht,regular_zero]
  rw [regular_part ht,regular_part (neg_ne_zero.mpr ht),(reversed ht).1]
  ring

end TriOctagon.OriginsProbe
