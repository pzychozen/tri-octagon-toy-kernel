module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# First spectral moments and the regularized spread
Here e i denotes the energy of mode i+1. No arithmetic bound is assumed
except when explicitly supplied as a hypothesis.
-/

@[expose] public section
namespace TriOctagon.SRGSpread
open Finset

noncomputable def mass (e : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, e i
noncomputable def moment (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((i:ℝ)+1) * e i
noncomputable def psi (ε : ℝ) (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  moment e n / (ε + mass e n)
noncomputable def lag (e : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((n:ℝ) - ((i:ℝ)+1)) * e i

variable {e : ℕ → ℝ} {ε C : ℝ} {n : ℕ}

theorem mass_nonneg (he : ∀ i, 0 ≤ e i) (n : ℕ) : 0 ≤ mass e n :=
  sum_nonneg fun i _ => he i

theorem mass_mono (he : ∀ i, 0 ≤ e i) {r s : ℕ} (h : r ≤ s) :
    mass e r ≤ mass e s :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ => he i

theorem moment_nonneg (he : ∀ i, 0 ≤ e i) (n : ℕ) : 0 ≤ moment e n :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (he i)

theorem deficit (he : ∀ i, 0 ≤ e i) (hε : 0 < ε) (n : ℕ) :
    (n:ℝ) - psi ε e n = ((n:ℝ)*ε + lag e n) / (ε + mass e n) := by
  have hn : ε + mass e n ≠ 0 := (add_pos_of_pos_of_nonneg hε (mass_nonneg he n)).ne'
  have hl : lag e n = (n:ℝ)*mass e n - moment e n := by
    unfold lag mass moment
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sub_mul _ _ _
  rw [hl,psi]
  field_simp
  ring

theorem deficit_bound (he : ∀ i, 0 ≤ e i) (hε : 0 < ε) {A B scale : ℝ}
    (a : 0 < A) (b : 0 ≤ B)
    (lower : A*scale ≤ ε + mass e n)
    (upper : (n:ℝ)*ε + lag e n ≤ B*scale) :
    (n:ℝ) - psi ε e n ≤ B/A := by
  rw [deficit he hε, div_le_div_iff₀ (add_pos_of_pos_of_nonneg hε (mass_nonneg he n)) a]
  nlinarith [mul_le_mul_of_nonneg_right upper a.le, mul_le_mul_of_nonneg_left lower b]

theorem early_mass (he : ∀ i, 0 ≤ e i) (hc : 0 ≤ C)
    {j : ℕ} (hj : 2*C ≤ j) (n : ℕ) :
    2*C * mass e n ≤ 2*C * mass e j + moment e n := by
  have hcut : 2*C * mass e n ≤ 2*C * mass e (min n j) + moment e n := by
    have eq : mass e (min n j) = ∑ i ∈ range n, if i < j then e i else 0 := by
      rw [← sum_filter, mass]
      congr 1
      ext i
      simp [lt_min_iff]
    rw [eq,mass,moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (he i))
    · rename_i g
      rw [mul_zero,zero_add]
      have hji : (j:ℝ) ≤ i := by exact_mod_cast le_of_not_gt g
      exact mul_le_mul_of_nonneg_right (by linarith) (he i)
  exact hcut.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (mass_mono he (min_le_right n j)) (by positivity)) _)

theorem bounded_iff (he : ∀ i, 0 ≤ e i) (hε : 0 < ε) :
    (∃ C : ℝ, ∀ n, psi ε e n ≤ C) ↔ (∃ M : ℝ, ∀ n, moment e n ≤ M) := by
  constructor
  · rintro ⟨c,h⟩
    have pos : 0 ≤ c := le_trans (div_nonneg (moment_nonneg he 0)
      (add_nonneg hε.le (mass_nonneg he 0))) (h 0)
    obtain ⟨j,hj⟩ := exists_nat_gt (2*c)
    refine ⟨2*c * (ε + mass e j),fun n => ?_⟩
    have b := (div_le_iff₀ (add_pos_of_pos_of_nonneg hε (mass_nonneg he n))).1 (h n)
    nlinarith [early_mass he pos hj.le n]
  · rintro ⟨M,h⟩
    refine ⟨M/ε,fun n => ?_⟩
    have hM := (moment_nonneg he n).trans (h n)
    unfold psi
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hε (mass_nonneg he n)) hε]
    nlinarith [mul_le_mul_of_nonneg_right (h n) hε.le,mul_nonneg hM (mass_nonneg he n)]

theorem intensity_scaling {a b scale : ℝ} (hε : 0 < ε) (ha : 0 < a) (hb : 0 ≤ b)
    (hscale : 1 < scale) :
    a / (ε+b) < (scale*a) / (ε+scale*b) := by
  have p : 0 < scale := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr hscale) (mul_pos hε ha)]

theorem single_mode (ε : ℝ) (n : ℕ) :
    psi ε (fun i => if i=n then 1 else 0) (n+1) = ((n:ℝ)+1)/(ε+1) := by
  simp [psi,mass,moment,mul_ite]

/-- For the analytic inputs, A can be a squared uniform coefficient bound.
The reciprocal differences telescope, avoiding any numerical zeta value. -/
theorem fourth_power {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i : ℕ, e i * ((i:ℝ)+1)^4 ≤ A) (n : ℕ) :
    moment e n ≤ 2*A - 2*A/((n:ℝ)+1) := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    let x := (n:ℝ)+1
    have hx : 1 ≤ x := by unfold x; simp
    have pos : 0 < x := by linarith
    have h1 : e n ≤ A/x^4 := (le_div_iff₀ (by positivity)).2 (h n)
    have h2 : x*(A/x^4) ≤ 2*A/x - 2*A/(x+1) := by
      field_simp
      nlinarith [mul_nonneg ha (show 0 ≤ 2*x^2-x-1 by nlinarith)]
    unfold moment at *
    rw [sum_range_succ, Nat.cast_succ]
    have h3 := (mul_le_mul_of_nonneg_left h1 pos.le).trans h2
    unfold x at h3
    linarith

theorem decay_suffices {A : ℝ} (he : ∀ i, 0 ≤ e i) (hε : 0 < ε) (ha : 0 ≤ A)
    (h : ∀ i : ℕ, e i * ((i:ℝ)+1)^4 ≤ A) :
    ∃ C : ℝ, ∀ n, psi ε e n ≤ C := by
  apply (bounded_iff he hε).2
  refine ⟨2*A,fun n => (fourth_power ha h n).trans ?_⟩
  exact sub_le_self _ (by positivity)

end TriOctagon.SRGSpread
