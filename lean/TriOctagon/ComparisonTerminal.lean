module

public import TriOctagon.ComparisonDistance

/-! HISTORY §§7–7.1. What can be inferred from published terminal
magnitudes, and what common phase registration can discard. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Comparison
open Historical HistoryChart HistoryRows Lens

/-- A six-place observation with at most one half unit of the last place.
The code doing the rounding is not part of this predicate. -/
def shown (z : Tri) (a b c : ℝ) :=
  |‖z 0‖-a| ≤ 0.0000005 ∧ |‖z 1‖-b| ≤ 0.0000005 ∧ |‖z 2‖-c| ≤ 0.0000005

theorem resolved {a b c t : ℝ} {x y : Tri} (ha : shown x a b c) (hy : shown y 1 1 1)
    (ht : 0 ≤ t)
    (h : t^2 < (|a-1|-0.000001)^2 + (|b-1|-0.000001)^2 + (|c-1|-0.000001)^2)
    (hu : 0.000001 ≤ |a-1| ∧ 0.000001 ≤ |b-1| ∧ 0.000001 ≤ |c-1|) :
    t < aligned x y := by
  have hc {r u v : ℝ} (hr : 0.000001 ≤ |r-1|)
      (hp : |u-r| ≤ 0.0000005) (hq : |v-1| ≤ 0.0000005) :
      (|r-1|-0.000001)^2 ≤ (u-v)^2 := by
    rw [sq_le_sq,abs_of_nonneg (sub_nonneg.mpr hr)]
    obtain ⟨l,k⟩ := abs_le.mp hp
    obtain ⟨m,n⟩ := abs_le.mp hq
    rcases le_total 1 r with a|a
    · rw [abs_of_nonneg (sub_nonneg.mpr a)]
      linarith [le_abs_self (u-v)]
    · rw [abs_of_nonpos (sub_nonpos.mpr a)]
      linarith [neg_le_abs (u-v)]
  obtain ⟨a₀,a₁,a₂⟩ := ha
  obtain ⟨b₀,b₁,b₂⟩ := hy
  obtain ⟨u₀,u₁,u₂⟩ := hu
  have hh := add_le_add (add_le_add (hc u₀ a₀ b₀) (hc u₁ a₁ b₁)) (hc u₂ a₂ b₂)
  exact (sq_lt_sq₀ ht (Real.sqrt_nonneg _)).mp ((h.trans_le hh).trans_le (amplitude_floor x y))

/-- Equation (14). Strict separation from L01 follows even if the three
phases of each displayed measurement are completely unknown. -/
theorem terminal {x y z u : Tri}
    (hx : shown x 1.554468 1.573421 2.085940)
    (hy : shown y 1.205126 1.213402 1.333129)
    (hz : shown z 0.980350 1.001439 1.023250)
    (hu : shown u 1 1 1) :
    1.347407 < aligned x u ∧ 0.445634 < aligned y u ∧ 0.030474 < aligned z u := by
  refine ⟨resolved hx hu ?_ ?_ ?_,resolved hy hu ?_ ?_ ?_,resolved hz hu ?_ ?_ ?_⟩ <;>
    norm_num [abs_of_pos,abs_of_neg]

/-- The entire aligned distance curve can vanish despite a strictly
positive lower bound on the memory difference after the initial time. -/
theorem hidden (a : Profile) {r : Levels} (h : box r) (n : ℕ) :
    aligned (raw a (plus r) n) (raw a (minus r) n) = 0 ∧
    2*(1-(99/100)^n)/9 ≤ mem a (plus r) n - mem a (minus r) n := by
  refine ⟨(aligned_zero _ _).mpr (same_series a h n).1.symm,?_⟩
  obtain ⟨he,hl⟩ := opposite a h n
  linarith

/-- A genuinely shared future innovation sequence may be time dependent.
Only equality up to the comparison time is needed. -/
theorem equal_drives (x y : ℕ → Tri) (u v : ℝ) (n : ℕ)
    (h : ∀ j, j < n → innovation (x j) = innovation (y j)) :
    memory x u n - memory y v n = (99/100)^n*(u-v) := by
  induction n with
  | zero => simp [memory]
  | succ n ih =>
    specialize ih (fun j hj => h j (by omega))
    simp only [memory,advance,h n (by omega),pow_succ]
    linear_combination (99/100)*ih

theorem half_threshold (n : ℕ) : (99/100 : ℝ)^n ≤ 1/2 ↔ 69 ≤ n := by
  constructor
  · intro h
    by_contra hn
    have e := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100)
      (by norm_num) (show n ≤ 68 by omega)
    have h₁ : (1:ℝ)/2 < (99/100)^68 := by norm_num
    exact (h₁.trans_le e).not_ge h
  · intro hn
    exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100)
      (by norm_num) hn).trans (by norm_num)

end TriOctagon.Comparison
