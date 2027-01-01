module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# A sharp three-point test for product dependence

Three symmetric splits of one product certify global dependence on the
product for any finite sum of monomials with nonnegative coefficients.
The proof uses the arithmetic/geometric mean inequality term by term.
It applies to extra readings and to products of action outputs.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.SRGRigidity

/-- Finite sums of monomials with nonnegative real coefficients. -/
inductive PositivePolynomial : (ℝ × ℝ → ℝ) → Prop
  | term (c : ℝ) (i j : ℕ) (hc : 0 ≤ c) :
      PositivePolynomial (fun z => c * (z.1 ^ i * z.2 ^ j))
  | add {P Q : ℝ × ℝ → ℝ} (hP : PositivePolynomial P) (hQ : PositivePolynomial Q) :
      PositivePolynomial (fun z => P z + Q z)

variable {P Q : ℝ × ℝ → ℝ}

theorem PositivePolynomial.mul_term (hp : PositivePolynomial P) (c : ℝ) (i j : ℕ) (hc : 0 ≤ c) :
    PositivePolynomial (fun z => P z * (c * (z.1 ^ i * z.2 ^ j))) := by
  induction hp with
  | term d m n hd =>
    convert term (d * c) (m + i) (n + j) (mul_nonneg hd hc) using 1
    funext z
    simp only [pow_add]
    ring
  | add _ _ ih ik =>
    simp only [add_mul]
    exact ih.add ik

theorem PositivePolynomial.mul (hp : PositivePolynomial P) (hq : PositivePolynomial Q) :
    PositivePolynomial (fun z => P z * Q z) := by
  induction hq with
  | term c i j hc => exact hp.mul_term c i j hc
  | add _ _ ih ik =>
    simp only [mul_add]
    exact ih.add ik

/-- The inductive presentation handles arbitrary finite index sets, repeated
exponents, and zero terms. -/
theorem positive_finite_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) (i j : ι → ℕ)
    (hc : ∀ k ∈ s, 0 ≤ c k) :
    PositivePolynomial (fun z => ∑ k ∈ s, c k * (z.1 ^ i k * z.2 ^ j k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PositivePolynomial.term 0 0 0 le_rfl
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (PositivePolynomial.term _ _ _ (hc k (Finset.mem_insert_self k s))).add
      (ih fun l hl => hc l (Finset.mem_insert_of_mem hl))

def ProductOnly (P : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ × ℝ, x.1 * x.2 = y.1 * y.2 → P x = P y

/-- Three symmetric splits with a common product. -/
structure Split where
  lo : ℝ
  mid : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo < hi
  same : lo * hi = mid ^ 2

def TripleTest (s : Split) (P : ℝ × ℝ → ℝ) : Prop :=
  P (s.lo, s.hi) = P (s.mid, s.mid) ∧ P (s.mid, s.mid) = P (s.hi, s.lo)

theorem ProductOnly.test (h : ProductOnly P) (s : Split) : TripleTest s P :=
  ⟨h _ _ (by simp only [← sq s.mid, s.same]),
    h _ _ (by simp only [← sq s.mid, ← s.same, mul_comm s.hi s.lo])⟩

/-- On this geometric progression of splits, unequal exponents force a
strict arithmetic/geometric mean inequality for the outer readings. -/
theorem unbalanced_term {a b m : ℝ} (ha : 0 < a) (hab : a < b) (same : a * b = m ^ 2)
    {i j : ℕ} (h : i ≠ j) :
    2 * (m ^ i * m ^ j) < a ^ i * b ^ j + b ^ i * a ^ j := by
  have hb : 0 < b := ha.trans hab
  have ne : a ^ i * b ^ j ≠ b ^ i * a ^ j := by
    intro e
    apply h
    apply (pow_right_strictMono₀ ((one_lt_div ha).mpr hab)).injective
    dsimp only
    rw [div_pow, div_pow]
    field_simp
    exact e.symm
  have shift (n : ℕ) : (m ^ n) ^ 2 = (m ^ 2) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have prod : (a ^ i * b ^ j) * (b ^ i * a ^ j) = (m ^ i * m ^ j) ^ 2 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_pow (_ ^ i) (_ ^ j), shift, shift,
      mul_comm b a, same]
  by_contra! le
  have nn : 0 ≤ a ^ i * b ^ j + b ^ i * a ^ j := by positivity
  nlinarith only [prod, sq_pos_of_ne_zero (sub_ne_zero.mpr ne), mul_self_le_mul_self nn le]

theorem PositivePolynomial.dichotomy (hp : PositivePolynomial P) (s : Split) :
    ProductOnly P ∨ 2 * P (s.mid, s.mid) < P (s.lo, s.hi) + P (s.hi, s.lo) := by
  induction hp with
  | term c i j hc =>
    rcases hc.eq_or_lt with h | h
    · left
      intro x y _
      simp [← h]
    by_cases he : i = j
    · left
      intro x y e
      simp only [he, ← mul_pow, e]
    · right
      dsimp only
      rw [← mul_add, mul_left_comm]
      exact mul_lt_mul_of_pos_left (unbalanced_term s.pos s.ordered s.same he) h
  | add _ _ ih ik =>
    rcases ih with h | h <;> rcases ik with k | k
    · left
      exact fun x y e => congrArg₂ (· + ·) (h x y e) (k x y e)
    · right
      dsimp only
      linarith only [(h.test s).1, (h.test s).2, k]
    · right
      dsimp only
      linarith only [(k.test s).1, (k.test s).2, h]
    · right
      dsimp only
      linarith only [h, k]

/-- Three one-step values certify global product dependence in this class.
For an action the polynomial to test is the product of its two outputs. -/
theorem PositivePolynomial.test_iff (hp : PositivePolynomial P) (s : Split) :
    TripleTest s P ↔ ProductOnly P := by
  refine ⟨fun test => ?_, fun h => h.test s⟩
  rcases hp.dichotomy s with h | h
  · exact h
  · linarith only [test.1, test.2, h]

def firstTriple : Split := ⟨9, 33, 121, by norm_num, by norm_num, by norm_num⟩

theorem first_triple_iff (hp : PositivePolynomial P) :
    (P (9, 121) = P (33, 33) ∧ P (33, 33) = P (121, 9)) ↔ ProductOnly P :=
  hp.test_iff firstTriple

/-- This formulation covers discrete domains too. Each next product and the
extra reading must agree with a positive polynomial on the state space. -/
theorem polynomial_certificate {S U : Type*} (step : U → S → S) (pair : S → ℝ × ℝ)
    (extra : ℝ × ℝ → ℝ) (next : U → ℝ × ℝ → ℝ)
    (rep : ∀ u s, (pair (step u s)).1 * (pair (step u s)).2 = next u (pair s))
    (hExtra : PositivePolynomial extra) (hNext : ∀ u, PositivePolynomial (next u))
    (split : Split) (tested : TripleTest split extra ∧ ∀ u, TripleTest split (next u)) :
    let height := fun s => (pair s).1 * (pair s).2
    (∀ x y, height x = height y → extra (pair x) = extra (pair y)) ∧
    (∀ u x y, height x = height y → height (step u x) = height (step u y)) := by
  dsimp only
  constructor
  · exact fun x y e => ((hExtra.test_iff split).mp tested.1) (pair x) (pair y) e
  · intro u x y e
    rw [rep, rep]
    exact (((hNext u).test_iff split).mp (tested.2 u)) (pair x) (pair y) e

/-- Any two distinct positive splits of a product have opposite orderings
of their coordinates. For every such ordering, a positive polynomial
can agree there and still fail the three-point test. -/
theorem two_insufficient {x y : ℝ × ℝ} (hx : x.1 < y.1) (hy : y.2 < x.2) :
    ∃ P, PositivePolynomial P ∧ P x = P y ∧ ¬ TripleTest firstTriple P := by
  refine ⟨fun z => (x.2 - y.2) * z.1 + (y.1 - x.1) * z.2, ?_, ?_, ?_⟩
  · simpa using (PositivePolynomial.term _ 1 0 (sub_nonneg.mpr hy.le)).add
      (PositivePolynomial.term _ 0 1 (sub_nonneg.mpr hx.le))
  · dsimp only
    ring
  · intro test
    rcases test with ⟨left, right⟩
    dsimp only [firstTriple] at left right
    linarith

end TriOctagon.SRGRigidity
