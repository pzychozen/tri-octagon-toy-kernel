module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith

/-! Finite hybrid accounts under the source's local and global work laws.
The cut powers require traces. These are not inferred from L² field data. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Route
open MeasureTheory

abbrev Signal := ℝ → ℝ

/-- One jump-free exchange segment, up through its pre-jump endpoint. -/
structure Segment where
  a : ℝ
  b : ℝ
  ordered : a ≤ b
  stores : Signal
  ball : Signal
  leftFlux : Signal
  rightFlux : Signal
  inside : Signal
  outside : Signal
  storesLaw : ∀ t ∈ Set.uIcc a b,
    HasDerivAt stores (-(inside t + outside t)) t
  ballLaw : ∀ t ∈ Set.uIcc a b,
    HasDerivAt ball (-(rightFlux t - leftFlux t) + inside t) t
  boundaryInt : IntervalIntegrable (fun t => rightFlux t - leftFlux t) volume a b
  outsideInt : IntervalIntegrable outside volume a b

def stock (s : Segment) (t : ℝ) := s.stores t + s.ball t
def flux (s : Segment) := ∫ t in s.a..s.b, s.rightFlux t - s.leftFlux t
def exterior (s : Segment) := ∫ t in s.a..s.b, s.outside t

theorem sumLaw (s : Segment) {t : ℝ} (ht : t ∈ Set.uIcc s.a s.b) :
    HasDerivAt (stock s) (-(s.rightFlux t-s.leftFlux t)-s.outside t) t := by
  have h := (s.storesLaw t ht).add (s.ballLaw t ht)
  rwa [show -(s.inside t + s.outside t) + (-(s.rightFlux t - s.leftFlux t) + s.inside t) =
    -(s.rightFlux t-s.leftFlux t)-s.outside t by ring] at h

theorem exchange (s : Segment) : stock s s.b - stock s s.a = -flux s - exterior s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => sumLaw s ht)
    (s.boundaryInt.neg.sub s.outsideInt)
  have hb : IntervalIntegrable (fun t => -(s.rightFlux t-s.leftFlux t)) volume s.a s.b :=
    s.boundaryInt.neg
  rw [intervalIntegral.integral_sub hb s.outsideInt,
    intervalIntegral.integral_neg] at h
  exact h.symm

/-- Segment k starts post-jump and the right-hand jump is charged to this segment.
A zero jump gives the continuous segment convention. -/
theorem regional (s : ℕ → Segment) (post jump : ℕ → ℝ) (N : ℕ)
    (start : ∀ k < N, post k = stock (s k) (s k).a)
    (finish : ∀ k < N, post (k+1) = stock (s k) (s k).b + jump k) :
    post N - post 0 = (∑ k ∈ Finset.range N, jump k) -
      (∑ k ∈ Finset.range N, flux (s k)) - ∑ k ∈ Finset.range N, exterior (s k) := by
  have step (k : ℕ) (hk : k ∈ Finset.range N) :
      post (k+1) - post k = jump k - flux (s k) - exterior (s k) := by
    rw [finish k (Finset.mem_range.mp hk),start k (Finset.mem_range.mp hk)]
    linarith only [exchange (s k)]
  rw [← Finset.sum_range_sub post,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl step

theorem covered (s : Segment) (h : ∀ t ∈ Set.uIcc s.a s.b, s.outside t = 0) :
    stock s s.b - stock s s.a = -flux s := by
  have he : exterior s = 0 := by
    unfold exterior
    rw [intervalIntegral.integral_congr (g := fun _ => 0) h]
    simp
  rw [exchange,he,sub_zero]

end TriOctagon.Route
