module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

/-!
# A finite test for two histories with specified Gram matrices

Both histories take values in any real inner product space. Expanding on
an orthonormal basis of the first history's span bounds the weighted sum
of synchronous inner products. The ambient dimension is unrestricted.
-/

@[expose] public section
namespace TriOctagon.SRGDTrace

open scoped RealInnerProductSpace
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem basis_bound (e v : κ → E) (unit : ∀ a, ‖e a‖ = 1) :
    (∑ a, ⟪e a, v a⟫)^2 ≤ (Fintype.card κ : ℝ) * ∑ a, ‖v a‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : κ => (1 : ℝ))
    (fun a => ⟪e a, v a⟫)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (Nat.cast_nonneg _))
  intro a _
  have t := real_inner_mul_inner_self_le (e a) (v a)
  rwa [← sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, unit,
    one_pow, one_mul] at t

/-- Expansion only on the first history's span also works against a vector
outside that span. -/
theorem span_expansion (S : Submodule ℝ E) (b : OrthonormalBasis κ ℝ S)
    (x : S) (y : E) :
    ∑ a, ⟪(b a : E), (x : E)⟫ * ⟪(b a : E), y⟫ = ⟪(x : E), y⟫ := by
  have h := congrArg (fun z : S => (z : E)) (b.sum_repr' x)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
  have g := congrArg (fun z : E => ⟪z, y⟫) h
  simpa only [sum_inner, real_inner_smul_left] using g

theorem weighted_trace (X Y : ι → E) (w : ι → ℝ) :
    (∑ i, w i * ⟪X i, Y i⟫)^2 ≤
      (Fintype.card ι : ℝ) * ∑ i, ∑ j, w i * w j * ⟪X i, X j⟫ * ⟪Y i, Y j⟫ := by
  classical
  let S := Submodule.span ℝ (Set.range X)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range X)
  let n := Module.finrank ℝ S
  let b : OrthonormalBasis (Fin n) ℝ S := stdOrthonormalBasis ℝ S
  let e : Fin n → E := fun a => (b a : E)
  let v : Fin n → E := fun a => ∑ i, (w i * ⟪e a, X i⟫) • Y i
  have unit : ∀ a, ‖e a‖ = 1 := fun a => b.orthonormal.norm_eq_one a
  have repr (i : ι) (y : E) : ∑ a, ⟪e a, X i⟫ * ⟪e a, y⟫ = ⟪X i, y⟫ :=
    span_expansion S b ⟨X i, Submodule.subset_span (Set.mem_range_self i)⟩ y
  have lhs : ∑ a, ⟪e a, v a⟫ = ∑ i, w i * ⟪X i, Y i⟫ := by
    simp only [v, inner_sum, real_inner_smul_right]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [← repr i, mul_sum]
    exact sum_congr rfl (fun a _ => mul_assoc _ _ _)
  have rhs : ∑ a, ‖v a‖^2 = ∑ i, ∑ j, w i * w j * ⟪X i, X j⟫ * ⟪Y i, Y j⟫ := by
    simp only [← real_inner_self_eq_norm_sq, v, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro j _
    rw [← repr i, mul_sum, sum_mul]
    refine sum_congr rfl ?_
    intro a _
    rw [real_inner_comm (Y i) (Y j)]
    ring
  have count : n ≤ Fintype.card ι := finrank_range_le_card (R := ℝ) X
  rw [← lhs, ← rhs]
  refine (basis_bound e v unit).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · rw [Fintype.card_fin]
    exact_mod_cast count
  · exact sum_nonneg (fun a _ => sq_nonneg _)

theorem common_gram (X Y : ι → E) (w : ι → ℝ) (T : ι → ι → ℝ)
    (hx : ∀ i j, ⟪X i,X j⟫ = T i j) (hy : ∀ i j, ⟪Y i,Y j⟫ = T i j) :
    (∑ i, w i * ⟪X i,Y i⟫)^2 ≤
      (Fintype.card ι : ℝ) * ∑ i, ∑ j, w i * w j * (T i j)^2 := by
  simpa only [hx,hy,sq,mul_assoc] using weighted_trace X Y w

theorem six_readings (T : Fin 6 → Fin 6 → ℝ) (c w : Fin 6 → ℝ)
    (cap : 6 * ∑ i, ∑ j, w i * w j * (T i j)^2 < 64)
    (obs : 64 ≤ (∑ i, w i * c i)^2) :
    ¬∃ X Y : Fin 6 → E, (∀ i j, ⟪X i,X j⟫ = T i j) ∧
      (∀ i j, ⟪Y i,Y j⟫ = T i j) ∧ (∀ i, ⟪X i,Y i⟫ = c i) := by
  rintro ⟨X,Y,hx,hy,sim⟩
  have g := common_gram X Y w T hx hy
  simp only [sim,Fintype.card_fin,Nat.cast_ofNat] at g
  exact cap.not_ge (obs.trans g)

end TriOctagon.SRGDTrace
