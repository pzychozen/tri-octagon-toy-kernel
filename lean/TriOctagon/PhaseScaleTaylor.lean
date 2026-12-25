module

public import TriOctagon.PhaseScaleOrder
public import Mathlib.Analysis.Complex.Schwarz

/-! Six applications of the Schwarz estimate control the order-six remainder uniformly. Averaging the two seed signs removes the fifth order. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric

def drop (f : ℂ → ℂ) (n : ℕ) : ℂ → ℂ := (Function.swap dslope 0)^[n] f

theorem next_drop (f : ℂ → ℂ) (n : ℕ) : drop f (n+1) = dslope (drop f n) 0 :=
  Function.iterate_succ_apply' _ n _

theorem drop_coefficient {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    drop f n 0 = iteratedDeriv n f 0 / n.factorial := by
  rw [drop,← (hf.hasFPowerSeriesAt.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1,
    ← FormalMultilinearSeries.coeff,FormalMultilinearSeries.coeff_iterate_fslope,
    FormalMultilinearSeries.coeff_ofScalars,zero_add]

theorem drop_bound {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ x ∈ ball (0:ℂ) r, ‖f x‖ ≤ M) (n : ℕ) :
    DifferentiableOn ℂ (drop f n) (ball 0 r) ∧
    ∀ x ∈ ball (0:ℂ) r, ‖drop f n x‖ ≤ M * (2/r)^n := by
  induction n with
  | zero => exact ⟨hf,by simpa [drop] using hb⟩
  | succ n ih =>
    rw [next_drop]
    constructor
    · intro x hx
      exact ((ih.1.analyticAt (isOpen_ball.mem_nhds hx)).dslope 0).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm : Set.MapsTo (drop f n) (ball 0 r)
          (closedBall (drop f n 0) (M*(2/r)^n+M*(2/r)^n)) := by
        intro a ha
        rw [mem_closedBall,dist_eq_norm]
        exact (norm_sub_le _ _).trans (add_le_add (ih.2 _ ha) (ih.2 _ (mem_ball_self hr)))
      refine (Complex.norm_dslope_le_div_of_mapsTo_ball ih.1 hm hx).trans ?_
      exact le_of_eq (by ring)

theorem expansion {f : ℂ → ℂ} (hv : ∀ n ≤ 3, drop f n 0 = 0) (z : ℂ) :
    f z = z^4 * drop f 4 0 + z^5 * drop f 5 0 + z^6 * drop f 6 z := by
  have h (n : ℕ) : drop f n z = drop f n 0 + z * drop f (n+1) z := by
    rw [next_drop,ds_identity]
    ring
  have e : f z = drop f 0 z := rfl
  rw [e,h 0,h 1,h 2,h 3,h 4,h 5,hv 0 (by decide),hv 1 (by decide),hv 2 (by decide),hv 3 le_rfl]
  ring

theorem symmetric_bound {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ x ∈ ball (0:ℂ) r, ‖f x‖ ≤ M)
    (hv : ∀ n ≤ 3, drop f n 0 = 0) {z : ℂ} (hz : z ∈ ball 0 r) (hs : f (-z) = f z) :
    ‖f z - z^4 * drop f 4 0‖ ≤ ‖z‖^6*(M*(2/r)^6) := by
  have h := (drop_bound hr hf hb 6).2
  have hn : -z ∈ ball 0 r := by simpa [mem_ball] using hz
  have e : f z - z^4 * drop f 4 0 = z^6 * ((drop f 6 z + drop f 6 (-z))/2) := by
    linear_combination (expansion hv z)/2 + (expansion hv (-z))/2 - hs/2
  rw [e,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_div,Complex.norm_ofNat]
  have ht := (norm_add_le _ _).trans (add_le_add (h z hz) (h _ hn))
  linarith

end TriOctagon.PhaseScale
