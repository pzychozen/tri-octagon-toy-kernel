module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Tactic.Linarith

/-! Paper A §7.2. Periodic variational products in normed rings and
the spectral interpretation in complete complex operator algebras. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Floquet
open Filter Topology

variable {A : Type*} [NormedRing A]

/-- Earlier factors on the right. Each factor acts after all its predecessors. -/
def transfer (J : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => J n * transfer J n

theorem one_step (J : ℕ → A) : transfer J 1 = J 0 := by simp [transfer]

theorem powers {p : ℕ} {J : ℕ → A} (hp : ∀ n, J (p+n) = J n) (n j : ℕ) :
    transfer J (p*n+j) = transfer J j * transfer J p ^ n := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have per (k : ℕ) : transfer J (p+k) = transfer J k * transfer J p := by
      induction k with
      | zero => simp [transfer]
      | succ k ihk =>
        rw [← Nat.add_assoc,transfer,hp,ihk,transfer,mul_assoc]
    rw [Nat.mul_succ,add_comm (p*n) p,add_assoc,per,ih,pow_succ,mul_assoc]

/-- Growth radius in real or complex operator coordinates. -/
def radius (M : A) : ℝ := gelfandRadius M

theorem complex_radius [NormedAlgebra ℂ A] [CompleteSpace A] (M : A) :
    radius M = (spectralRadius ℂ M).toReal := by
  rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.toReal_ofReal (gelfandRadius_nonneg M)]
  rfl

theorem root_limit (M : A) :
    Tendsto (fun n : ℕ => ‖M^n‖ ^ ((n:ℝ)⁻¹)) atTop (𝓝 (radius M)) :=
  tendsto_gelfandRadius M

/-- For any exponential rate strictly above the period radius, the bound holds
at all sufficiently large period counts, whether or not the matrix is normal. -/
theorem eventually_below (M : A) {q : ℝ} (hq : radius M < q) :
    ∀ᶠ n : ℕ in atTop, ‖M^n‖ < q^n := by
  filter_upwards [(root_limit M).eventually_lt_const hq, eventually_gt_atTop 0] with n hn hn'
  have h := pow_lt_pow_left₀ hn (Real.rpow_nonneg (norm_nonneg _) _) hn'.ne'
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) hn'.ne'] at h
  exact h

theorem eventually_above (M : A) {q : ℝ} (hp : 0 ≤ q) (hq : q < radius M) :
    ∀ᶠ n : ℕ in atTop, q^n < ‖M^n‖ := by
  filter_upwards [(root_limit M).eventually_const_lt hq, eventually_gt_atTop 0] with n hn hn'
  have h := pow_lt_pow_left₀ hn hp hn'.ne'
  rw [Real.rpow_inv_natCast_pow (norm_nonneg _) hn'.ne'] at h
  exact h

/-- A uniform geometric envelope for all offsets within a period, after
a common finite transient. The hypothesis concerns the product, not each J. -/
theorem stable {p : ℕ} {J : ℕ → A} (hp : ∀ n, J (p+n) = J n)
    (h : radius (transfer J p) < 1) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ j < p, ‖transfer J (p*n+j)‖ ≤ C * q^n := by
  obtain ⟨q,hq,hq'⟩ := exists_between h
  have hpos : 0 < q := lt_of_le_of_lt (gelfandRadius_nonneg _) hq
  let C := 1 + ∑ j ∈ Finset.range p, ‖transfer J j‖
  have hc : 0 < C := by unfold C; positivity
  refine ⟨q,C,hpos,hq',hc,?_⟩
  filter_upwards [eventually_below (transfer J p) hq] with n hn
  intro j hj
  have hu := Finset.single_le_sum (f := fun i => ‖transfer J i‖)
    (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hj)
  rw [powers hp]
  exact (norm_mul_le _ _).trans (mul_le_mul (show ‖transfer J j‖ ≤ C by unfold C; linarith)
    hn.le (norm_nonneg _) hc.le)

/-- Above one, the period-boundary operator norms diverge exponentially. -/
theorem unstable {p : ℕ} {J : ℕ → A} (hp : ∀ n, J (p+n) = J n)
    (h : 1 < radius (transfer J p)) :
    ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in atTop, q^n < ‖transfer J (p*n)‖ := by
  obtain ⟨q,hq,hq'⟩ := exists_between h
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_above _ (by linarith : 0 ≤ q) hq'] with n hn
  simpa [powers hp n 0,transfer] using
    (show q^n < ‖transfer J (p*n+0)‖ by rw [powers hp,transfer,one_mul]; exact hn)

theorem square_zero_radius {M : A} (he : M^2 = 0) : radius M = 0 := by
  have h := gelfandRadius_pow_of_ne_zero M (by decide : (2:ℕ) ≠ 0)
  rw [he,gelfandRadius_zero] at h
  exact eq_zero_of_pow_eq_zero h.symm

end TriOctagon.Floquet
