module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A finite trace test for reciprocal-conjugate nodes

The finite support is indexed injectively. Positive real weights can count
multiplicities. Equality of paired weights gives Hermitian symmetry. The
real-part criterion itself needs only positivity. No sequence beyond the
first card − 1 positive and negative power sums occurs in the square test.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SRGTraceTest

open Polynomial
open scoped ComplexConjugate

variable {ι : Type*} {z : ι → ℂ} {w : ι → ℝ} {σ : Equiv.Perm ι}

/-- The symmetry of the support. A separate assumption excludes zero. -/
def Paired (z : ι → ℂ) (σ : Equiv.Perm ι) : Prop :=
  ∀ i, z (σ i) = (conj (z i))⁻¹

/-- The form on values, linear in the first argument. -/
def form [Fintype ι] (w : ι → ℝ) (σ : Equiv.Perm ι) (f g : ι → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * (f i * conj (g (σ i)))

theorem paired_twice (inj : Function.Injective z) (pair : Paired z σ) :
    Function.Involutive σ := by
  intro i
  apply inj
  rw [pair,pair,map_inv₀,starRingEnd_self_apply,inv_inv]

theorem fixed_iff (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (pair : Paired z σ) (i : ι) : σ i = i ↔ ‖z i‖ = 1 := by
  constructor
  · intro h
    have e := congrArg norm (pair i)
    rw [h,norm_inv,Complex.norm_conj] at e
    have p := norm_pos_iff.mpr (nz i)
    have q : ‖z i‖ * ‖z i‖ = 1 := by
      conv_lhs => lhs; rw [e]
      exact inv_mul_cancel₀ p.ne'
    nlinarith
  · intro h
    apply inj
    rw [pair,← Complex.inv_eq_conj h,inv_inv]

variable [Fintype ι]

theorem hermitian (double : Function.Involutive σ) (same : ∀ i, w (σ i) = w i)
    (f g : ι → ℂ) : conj (form w σ f g) = form w σ g f := by
  unfold form
  rw [map_sum,← Equiv.sum_comp σ (fun i => (w i : ℂ) * (g i * conj (f (σ i))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, Complex.conj_ofReal,starRingEnd_self_apply,same,double i]
  ring

theorem fixed_nonneg (pos : ∀ i, 0 < w i) (fixed : ∀ i, σ i = i)
    (f : ι → ℂ) : 0 ≤ (form w σ f f).re := by
  unfold form
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [fixed, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (pos i).le (Complex.normSq_nonneg _)

/-- An exchanged pair gives a negative direction with exactly two nonzero values. -/
theorem negative_pair (double : Function.Involutive σ) {i : ι} (move : σ i ≠ i)
    (w : ι → ℝ) : ∃ f : ι → ℂ, form w σ f f = -((w i : ℂ) + w (σ i)) := by
  classical
  let f := fun j => if j = i then (1 : ℂ) else if j = σ i then -1 else 0
  refine ⟨f,?_⟩
  unfold form
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨move, Finset.mem_univ _⟩),
      Finset.sum_eq_zero]
  · simp [f,move,double i]
    ring
  · intro j hj
    obtain ⟨ne',mem⟩ := Finset.mem_erase.mp hj
    have ne := (Finset.mem_erase.mp mem).1
    simp [f,ne,ne']

theorem form_test (pos : ∀ i, 0 < w i) (double : Function.Involutive σ) :
    (∀ f : ι → ℂ, 0 ≤ (form w σ f f).re) ↔ ∀ i, σ i = i := by
  refine ⟨fun h i => ?_,fixed_nonneg pos⟩
  by_contra move
  obtain ⟨f,e⟩ := negative_pair double move w
  have he := h f
  rw [e] at he
  simp only [Complex.neg_re,Complex.add_re,Complex.ofReal_re] at he
  linarith [pos i,pos (σ i)]

/-- Interpolation uses all distinct nodes, including repeated roots only once. -/
theorem interpolate_values (inj : Function.Injective z) (f : ι → ℂ) :
    ∃ p : ℂ[X], p.degree < (Fintype.card ι : WithBot ℕ) ∧ ∀ i, p.eval (z i) = f i := by
  classical
  have distinct : Set.InjOn z (↑(Finset.univ : Finset ι)) := inj.injOn
  exact ⟨Lagrange.interpolate Finset.univ z f,Lagrange.degree_interpolate_lt f distinct,
    fun i => Lagrange.eval_interpolate_at_node f distinct (Finset.mem_univ i)⟩

theorem polynomial_test (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (pair : Paired z σ) (pos : ∀ i, 0 < w i) :
    (∀ p : ℂ[X], p.degree < (Fintype.card ι : WithBot ℕ) →
      0 ≤ (form w σ (fun i => p.eval (z i)) (fun i => p.eval (z i))).re) ↔
      ∀ i, ‖z i‖ = 1 := by
  have eq : (∀ i, σ i = i) ↔ ∀ i, ‖z i‖ = 1 := forall_congr' (fixed_iff inj nz pair)
  rw [← eq,← form_test pos (paired_twice inj pair)]
  constructor
  · intro h f
    obtain ⟨p,d,e⟩ := interpolate_values inj f
    simpa only [e] using h p d
  · exact fun h p _ => h (fun i => p.eval (z i))

/-- Weighted power sums, indexed by signed integers. -/
def moment (z : ι → ℂ) (w : ι → ℝ) (n : ℤ) : ℂ :=
  ∑ i, (w i : ℂ) * z i ^ n

theorem moment_conj (pair : Paired z σ) (same : ∀ i, w (σ i) = w i) (n : ℤ) :
    conj (moment z w n) = moment z w (-n) := by
  unfold moment
  rw [map_sum,← Equiv.sum_comp σ (fun i => (w i : ℂ) * z i ^ (-n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,Complex.conj_ofReal,map_zpow₀,same,pair,zpow_neg,inv_zpow,inv_inv]

/-- Toeplitz matrix with row r and column s indexed by moment s − r. -/
def traceForm (z : ι → ℂ) (w : ι → ℝ) {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∑ r, ∑ s, conj (b r) * a s * moment z w ((s.val : ℤ) - r.val)

/-- Evaluate a polynomial given by its first n coefficients. -/
def values (z : ι → ℂ) {n : ℕ} (a : Fin n → ℂ) (i : ι) : ℂ :=
  ∑ s, a s * z i ^ s.val

omit [Fintype ι] in
theorem power_entry (nz : ∀ i, z i ≠ 0) (pair : Paired z σ) (i : ι) (r s : ℕ) :
    z i ^ s * conj (z (σ i) ^ r) = z i ^ ((s : ℤ) - r) := by
  rw [pair,map_pow,map_inv₀,starRingEnd_self_apply,zpow_sub₀ (nz i),
    zpow_natCast,zpow_natCast,inv_pow,div_eq_mul_inv]

theorem trace_identity (nz : ∀ i, z i ≠ 0) (pair : Paired z σ)
    (w : ι → ℝ) {n : ℕ} (a b : Fin n → ℂ) :
    traceForm z w a b = form w σ (values z a) (values z b) := by
  unfold traceForm moment form values
  simp only [map_sum,map_mul,Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => ?_
  rw [← power_entry nz pair]
  ring

/-- The trace criterion uses one square array of order equal to the number
of distinct nodes. Equal weights on paired nodes make the array Hermitian. -/
theorem trace_test (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (pair : Paired z σ) (pos : ∀ i, 0 < w i) :
    (∀ a : Fin (Fintype.card ι) → ℂ, 0 ≤ (traceForm z w a a).re) ↔ ∀ i, ‖z i‖ = 1 := by
  constructor
  · intro h
    apply (polynomial_test inj nz pair pos).mp
    intro p d
    have hd : p ∈ degreeLT ℂ (Fintype.card ι) := mem_degreeLT.mpr d
    let a := degreeLTEquiv ℂ (Fintype.card ι) ⟨p,hd⟩
    have e : (fun i => p.eval (z i)) = values z a :=
      funext fun i => eval_eq_sum_degreeLTEquiv hd (z i)
    rw [e,← trace_identity nz pair]
    exact h a
  · intro h a
    rw [trace_identity nz pair]
    exact fixed_nonneg pos (fun i => (fixed_iff inj nz pair i).mpr (h i)) _

/-- A single off-circle node supplies an explicit exact obstruction, with
value minus the sum of the two exchanged weights. -/
theorem polynomial_witness (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (pair : Paired z σ) (w : ι → ℝ) {i : ι} (off : ‖z i‖ ≠ 1) :
    ∃ p : ℂ[X], p.degree < (Fintype.card ι : WithBot ℕ) ∧
      form w σ (fun j => p.eval (z j)) (fun j => p.eval (z j)) =
        -((w i : ℂ) + w (σ i)) := by
  have move : σ i ≠ i := mt (fixed_iff inj nz pair i).mp off
  obtain ⟨f,e⟩ := negative_pair (paired_twice inj pair) move w
  obtain ⟨p,d,v⟩ := interpolate_values inj f
  exact ⟨p,d,by simpa only [v] using e⟩

end TriOctagon.SRGTraceTest
