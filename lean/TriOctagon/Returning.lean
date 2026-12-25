module

public import TriOctagon.NestedLimit
public import TriOctagon.Coherence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# RET returning blocks at the PHASE tuple

The Pi norm is the largest component modulus. We use this norm both for
the returning-block cap and for the three-step estimate. The scalar chord
has the same bound as in the paper's Euclidean argument.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Returning
open Native Bearings Symmetry
open scoped Real

def K : ℝ := 1001/1000
def cap := Real.sqrt K
def cost : ℝ := 53717/500000

theorem cap_sq : cap ^ 2 = K := Real.sq_sqrt (by norm_num [K])
theorem cap_pos : 0 < cap := by unfold cap K; positivity
theorem cap_small : cap < 3 := by nlinarith [cap_sq,show K < 9 by norm_num [K]]

theorem coeff_pos {x : Tri} (hx : ‖x‖ ≤ 3) (i : ZMod 3) : 0 < coeff i ‖x i‖ := by
  unfold coeff
  nlinarith [(phaseWells_bounds i).1, (norm_le_pi_norm x i).trans hx, norm_nonneg (x i)]

theorem stage_upper {M : ℝ} {x : Tri} (hx : ‖x‖ ≤ 3) (hm : ‖x‖ ≤ M) (i : ZMod 3) :
    ‖phaseStep x i‖ ≤ coeff i ‖x i‖ * ‖x i‖ + M/30 := by
  have hn := norm_add_le (x (i-1)) (x (i+1))
  have hu := (norm_le_pi_norm x (i-1)).trans hm
  have hv := (norm_le_pi_norm x (i+1)).trans hm
  rw [phaseStep, norm_step]
  change ‖stage x i‖ ≤ _
  rw [stage_eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (coeff_pos hx i), norm_div,
    show ‖(60:ℂ)‖ = 60 by norm_num]
  linarith

/-- A component below the cap is bounded using the divided difference at the cap. -/
theorem scalar_upper {r M k : ℝ} (hr : 0 ≤ r) (hm : r ≤ M) (hk : k ≤ K) (hc : cap ≤ M) :
    (1-1/30+(k-r^2)/10)*r + M/30 ≤ M ∧
    (cap < M → (1-1/30+(k-r^2)/10)*r + M/30 < M) := by
  have he := mul_le_mul_of_nonneg_right hk hr
  rcases le_or_gt r cap with hl | hl
  · have h1 : 0 ≤ (cap-r)*(2*K-r*(cap+r)) := by
      apply mul_nonneg (sub_nonneg.mpr hl)
      have ht := mul_le_mul hl (show cap+r ≤ cap+cap by linarith) (by linarith) cap_pos.le
      nlinarith [cap_sq]
    have h2 : 0 ≤ (cap-r)*(1-1/30-2*K/10) :=
      mul_nonneg (sub_nonneg.mpr hl) (by norm_num [K])
    constructor
    · linarith [congrArg (fun z : ℝ => z*r) cap_sq]
    · intro h
      linarith [congrArg (fun z : ℝ => z*r) cap_sq]
  · have h1 : K < r^2 := by nlinarith [cap_sq,cap_pos]
    have h2 := mul_pos (sub_pos.mpr h1) (cap_pos.trans hl)
    constructor
    · linarith
    · intro _
      linarith

theorem bound_step {M : ℝ} (hc : cap ≤ M) (hm : M ≤ 3) {x : Tri} (hx : ‖x‖ ≤ M) :
    ‖phaseStep x‖ ≤ M ∧ (cap < M → ‖phaseStep x‖ < M) := by
  have h (i : ZMod 3) := scalar_upper (norm_nonneg (x i)) ((norm_le_pi_norm x i).trans hx)
    (phaseWells_bounds i).2 hc
  have hp := cap_pos.trans_le hc
  exact ⟨(pi_norm_le_iff_of_nonneg hp.le).mpr fun i =>
    (stage_upper (hx.trans hm) hx i).trans (h i).1, fun hh =>
    (pi_norm_lt_iff hp).mpr fun i => (stage_upper (hx.trans hm) hx i).trans_lt ((h i).2 hh)⟩

theorem iter_bound {M : ℝ} (hc : cap ≤ M) (hm : M ≤ 3) {x : Tri} (hx : ‖x‖ ≤ M) (p : ℕ) :
    ‖phaseStep^[p] x‖ ≤ M := by
  induction p with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact (bound_step hc hm ih).1

theorem cap_return {x : Tri} {p : ℕ} {μ : ℂ} (hp : 0 < p) (hx : ‖x‖ ≤ 3)
    (hu : ‖μ‖ = 1) (he : phaseStep^[p] x = rotate μ x) (t : ℕ) :
    ‖phaseStep^[t] x‖ ≤ cap := by
  have h0 : ‖x‖ ≤ cap := by
    by_contra! h
    cases p with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply'] at he
      have ht := (bound_step h.le hx (iter_bound h.le hx le_rfl n)).2 h
      rw [he,show rotate μ x = μ • x by rfl,norm_smul,hu,one_mul] at ht
      exact lt_irrefl _ ht
  exact iter_bound le_rfl cap_small.le h0 t

theorem prestage_cost {x : Tri} (hx : ‖x‖ ≤ cap) (i : ZMod 3) :
    ‖stage x i - x i‖ ≤ 1001/10000 * ‖x‖ := by
  have he : stage x i - x i = ((coeff i ‖x i‖ - 1:ℝ):ℂ)*x i + (x (i-1)+x (i+1))/60 := by
    rw [stage_eq]; push_cast; ring
  have hb : ‖x i‖^2 ≤ 1001/1000 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans hx) 2).trans cap_sq.le
  have hc : |coeff i ‖x i‖-1| ≤ 1001/10000-1/30 := by
    unfold coeff
    rw [abs_le]
    constructor <;> linarith [(phaseWells_bounds i).1,(phaseWells_bounds i).2,sq_nonneg ‖x i‖]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, show ‖(60:ℂ)‖ = 60 by norm_num]
  linarith [mul_le_mul hc (norm_le_pi_norm x i) (norm_nonneg _) (by norm_num),
    norm_add_le (x (i-1)) (x (i+1)), norm_le_pi_norm x (i-1), norm_le_pi_norm x (i+1)]

theorem step_cost {x : Tri} (hx : ‖x‖ ≤ cap) : ‖phaseStep x - x‖ ≤ cost * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by unfold cost; positivity)).mpr
  intro i
  let u := kick (1/300) (stage x) i
  have hu : |u| ≤ 1/150 := by
    unfold u kick pair
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/300)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))) (by norm_num)).trans
        (by norm_num)
  have h₁ := prestage_cost hx i
  have h₂ := norm_sub_le (stage x i - x i) (-x i)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h₂
  have h₃ : ‖rotor u-1‖ ≤ 1/150 := by
    simpa only [rotor_zero,sub_zero] using (rotor_chord u 0).trans (by simpa using hu)
  have he : phaseStep x i - x i = stage x i * (rotor u-1) + (stage x i - x i) := by
    change stage x i * rotor u - x i = _
    ring
  rw [Pi.sub_apply, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  unfold cost
  linarith [norm_le_pi_norm x i, mul_le_mul_of_nonneg_left h₃ (norm_nonneg (stage x i))]

private theorem triangle {x y z : Tri} {μ : ℂ} {M : ℝ} (h₁ : ‖y-x‖ ≤ M)
    (h₂ : ‖z-y‖ ≤ M) (h₃ : ‖μ • x-z‖ ≤ M) : ‖μ-1‖*‖x‖ ≤ 3*M := by
  have h₄ := norm_add_le (μ • x-z) (z-y)
  have h₅ := norm_add_le (μ • x-y) (y-x)
  rw [sub_add_sub_cancel] at h₄ h₅
  rw [← norm_smul, sub_smul, one_smul]
  linarith

theorem triangle_cycle {x y z : Tri} {μ : ℂ} (hu : ‖μ‖ = 1) (hn : x ≠ 0)
    (hx : ‖y-x‖ ≤ cost * ‖x‖) (hy : ‖z-y‖ ≤ cost * ‖y‖) (hz : ‖μ • x-z‖ ≤ cost * ‖z‖) :
    ‖μ-1‖ ≤ 161151/500000 := by
  let M := max ‖x‖ (max ‖y‖ ‖z‖)
  have hm : 0 < M := (norm_pos_iff.mpr hn).trans_le (le_max_left _ _)
  have hc : 0 ≤ cost := by norm_num [cost]
  have h₁ : ‖y-x‖ ≤ cost*M := hx.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
  have h₂ : ‖z-y‖ ≤ cost*M := hy.trans
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hc)
  have h₃ : ‖μ • x-z‖ ≤ cost*M := hz.trans
    (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hc)
  have h₄ : ‖μ • y-μ • x‖ ≤ cost*M := by rw [← smul_sub,norm_smul,hu,one_mul]; exact h₁
  have h₅ : ‖μ • z-μ • y‖ ≤ cost*M := by rw [← smul_sub,norm_smul,hu,one_mul]; exact h₂
  have h : ‖μ-1‖*M ≤ 3*(cost*M) := by
    unfold M
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_max_of_nonneg _ _ (norm_nonneg _)]
    exact max_le (triangle h₁ h₂ h₃) (max_le (triangle h₂ h₃ h₄) (triangle h₃ h₄ h₅))
  exact (le_of_mul_le_mul_right (h.trans_eq (by unfold cost; ring)) hm)

theorem chord {x : Tri} {μ : ℂ} (hx : ‖x‖ ≤ 3) (hn : x ≠ 0)
    (hu : ‖μ‖ = 1) (he : phaseStep^[3] x = rotate μ x) : ‖μ-1‖ ≤ 161151/500000 := by
  have h (n : ℕ) := step_cost (cap_return (by norm_num : 0 < 3) hx hu he n)
  have h₂ := h 2
  rw [← Function.iterate_succ_apply' phaseStep 2 x, he] at h₂
  exact triangle_cycle hu hn (h 0) (h 1) h₂

theorem angle {μ : ℂ} (hu : ‖μ‖ = 1) (hc : ‖μ-1‖ ≤ 161151/500000) :
    |μ.arg| ≤ 2*Real.arcsin (161151/1000000) := by
  have hs : ‖μ-1‖^2 = 2-2*Real.cos μ.arg := by
    rw [Complex.norm_sub_sq_eq_norm_sq_add_norm_sq_sub, hu, norm_one,
      Complex.cos_arg (norm_ne_zero_iff.mp (by simp [hu])), hu]
    have hm := Complex.norm_mul_cos_arg μ
    rw [hu,one_mul] at hm
    simp [hm]
    ring
  have ht : Real.sin (|μ.arg|/2) ^ 2 = ‖μ-1‖^2 / 4 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Real.cos_abs, hs]
    ring
  have hp : |μ.arg|/2 ≤ Real.arcsin (161151/1000000) := by
    apply (Real.le_arcsin_iff_sin_le ⟨by linarith [abs_nonneg μ.arg, Real.pi_pos],
      by linarith [Complex.abs_arg_le_pi μ]⟩ (by norm_num : (161151/1000000:ℝ) ∈ Set.Icc (-1) 1)).mpr
    nlinarith [norm_nonneg (μ-1)]
  linarith

theorem exclude_quarter {x : Tri} {μ : ℂ} (hx : ‖x‖ ≤ 3) (hn : x ≠ 0)
    (hu : ‖μ‖ = 1) (he : phaseStep^[3] x = rotate μ x) :
    μ ≠ Complex.I ∧ μ ≠ -Complex.I := by
  have h := chord hx hn hu he
  have hi := Complex.abs_im_le_norm (μ-1)
  constructor <;> intro e <;> rw [e] at hi h <;> norm_num at hi <;> linarith

end TriOctagon.Returning
