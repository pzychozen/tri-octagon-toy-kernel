module

public import TriOctagon.OriginsRemoval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Equation (20). Divide sine and cosine with analytic remainders at
zero to justify the three terms after subtraction. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real


namespace Cycle

def part (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ := (Function.swap dslope 0)^[n] f

theorem next_part (f : ℝ → ℝ) (n : ℕ) : part f (n+1) = dslope (part f n) 0 :=
  Function.iterate_succ_apply' _ n _

variable {f : ℝ → ℝ}

theorem part_at (hf : AnalyticAt ℝ f 0) (n : ℕ) : AnalyticAt ℝ (part f n) 0 := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [next_part]; exact ih.dslope 0

theorem value (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    part f n 0 = iteratedDeriv n f 0 / (n.factorial : ℝ) := by
  rw [part,← (hf.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1,
    ← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,
    FormalMultilinearSeries.coeff_ofScalars,zero_add]

theorem extract_part (hf : AnalyticAt ℝ f 0) (n : ℕ) (x : ℝ) :
    part f n x = iteratedDeriv n f 0/(n.factorial:ℝ) + x * part f (n+1) x := by
  rw [← value hf,next_part]
  have h : x * dslope (part f n) 0 x = part f n x - part f n 0 := by
    simpa using sub_smul_dslope (part f n) 0 x
  rw [h]
  ring

theorem sine (x : ℝ) : sin x = x * part sin 1 x := by
  simpa [show part sin 0 = sin from rfl] using extract_part Real.analyticAt_sin 0 x

theorem sin_series (x : ℝ) : part sin 1 x =
    1 - x^2/6 + x^4/120 - x^6/5040 + x^8 * part sin 9 x := by
  have he := extract_part Real.analyticAt_sin
  rw [he 1,he 2,he 3,he 4,he 5,he 6,he 7,he 8]
  norm_num [Nat.factorial,iteratedDeriv_succ]
  ring

theorem cos_series (x : ℝ) : cos x =
    1 - x^2/2 + x^4/24 - x^6/720 + x^8 * part cos 8 x := by
  have he := extract_part Real.analyticAt_cos
  change part cos 0 x = _
  rw [he 0,he 1,he 2,he 3,he 4,he 5,he 6,he 7]
  norm_num [Nat.factorial,iteratedDeriv_succ]
  ring

def P (x : ℝ) := 1 - x^2/3 - x^4/45 - 2*x^6/945

def residue (x : ℝ) := (part cos 8 x - P x * part sin 9 x
    - 1/15120 + 1/5400 - 2/5670 + x^2*(2/113400 - 1/226800)
    - 2*x^4/4762800) / part sin 1 x

theorem residue_analytic : AnalyticAt ℝ residue 0 := by
  have hp : part sin 1 0 = 1 := by simp [sin_series]
  have hs := part_at Real.analyticAt_sin 9
  have hc := part_at Real.analyticAt_cos 8
  unfold residue P
  apply AnalyticAt.div _ (part_at Real.analyticAt_sin 1) (by rw [hp]; norm_num)
  generalize part cos 8 = A at hc ⊢
  generalize part sin 9 = B at hs ⊢
  fun_prop

theorem expansion {x : ℝ} (h : sin x ≠ 0) :
    x * (cos x / sin x) = P x + x^8*residue x := by
  rw [sine x] at h ⊢
  have hx := left_ne_zero_of_mul h
  have hy := right_ne_zero_of_mul h
  unfold residue P
  field_simp
  rw [sin_series,cos_series]
  ring

end Cycle

end TriOctagon.OriginsProbe
