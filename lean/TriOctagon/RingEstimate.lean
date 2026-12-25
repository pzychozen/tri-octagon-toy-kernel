module

public import TriOctagon.DigitInputs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.BigOperators.Intervals

/-! Paired modes of the zero-excluded ring spectrum at p = 3/2. -/

@[expose] public section
noncomputable section
namespace TriOctagon.RingEstimate
open Filter Topology
open scoped Real

theorem sine_excess {q : ℝ} (hq : 0 < q) (hu : q ≤ π/2) :
    0 ≤ (q / Real.sin q)^3 - 1 ∧ (q / Real.sin q)^3 - 1 ≤ π^3*q^2/16 := by
  have hl := Real.mul_le_sin hq.le hu
  have hp : 0 < Real.sin q := lt_of_lt_of_le (by positivity) hl
  have hs := Real.sin_le hq.le
  constructor
  · exact sub_nonneg.mpr (one_le_pow₀ ((one_le_div hp).mpr hs))
  have he : q^3 - Real.sin q ^3 ≤ (q^3/6)*(3*q^2) := by
    calc
      _ = (q - Real.sin q)*(q^2 + q*Real.sin q + Real.sin q^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · linarith only [Real.sin_ge_sub_cube hq.le]
        · nlinarith [pow_le_pow_left₀ hp.le hs 2]
  have hd := pow_le_pow_left₀ (by positivity) hl 3
  rw [div_pow,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  calc
    _ ≤ (q^3/6)*(3*q^2) + Real.sin q ^3 := by linarith only [he]
    _ = π^3*q^2/16 * (2/π*q)^3 + Real.sin q ^3 := by field_simp; ring
    _ ≤ _ := by rw [add_mul,one_mul]; gcongr

def kernel (L : ℝ) (n j : ℕ) :=
  (L / (2*(n:ℝ)*Real.sin (π*((j:ℝ)+1)/n)))^3

def factor (L : ℝ) := L^3/(4*π^3)
def scale (L : ℝ) (n : ℕ) := L^3*π^2/(64*(n:ℝ)^2)
def harmonic (m : ℕ) := ∑ j ∈ Finset.range m, 1/((j:ℝ)+1)
def count (n : ℕ) := (n-1)/2
def mid (L : ℝ) (n : ℕ) := if n%2 = 0 then L^3/(8*(n:ℝ)^3) else 0
def trace (L : ℝ) (n : ℕ) := ∑ j ∈ Finset.range (n-1), kernel L n j

theorem mode_bound {n j : ℕ} (hj : j < count n) {L : ℝ} (hL : 0 < L) :
    0 ≤ 2*kernel L n j - factor L * Digits.term j ∧
    2*kernel L n j - factor L * Digits.term j ≤ scale L n * (1/((j:ℝ)+1)) := by
  unfold count at hj
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : 2*((j:ℝ)+1) ≤ n := by exact_mod_cast (show 2*(j+1) ≤ n by omega)
  let q := π*((j:ℝ)+1)/n
  have hp : 0 < q := by unfold q; positivity
  have hu : q ≤ π/2 := by
    unfold q
    rw [div_le_div_iff₀ hn (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  have hs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have he : 2*kernel L n j - factor L * Digits.term j =
      factor L * Digits.term j * ((q/Real.sin q)^3-1) := by
    unfold kernel factor Digits.term
    unfold q at *
    field_simp
    ring
  have hf : 0 ≤ factor L * Digits.term j := by unfold factor Digits.term; positivity
  rw [he]
  refine ⟨mul_nonneg hf (sine_excess hp hu).1,?_⟩
  apply (mul_le_mul_of_nonneg_left (sine_excess hp hu).2 hf).trans_eq
  unfold factor Digits.term scale q
  field_simp
  norm_num

private def F (m : ℕ) : ℝ := 1/(2*(m:ℝ)^2)

private theorem from_next (m : ℕ) (hm : 1 ≤ m) :
    Digits.term m ≤ F m - F (m+1) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold F Digits.term
  push_cast
  field_simp
  nlinarith

theorem tail (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ Digits.zetaThree - ∑ j ∈ Finset.range m, Digits.term j ∧
    Digits.zetaThree - ∑ j ∈ Finset.range m, Digits.term j ≤ 1/(2*(m:ℝ)^2) := by
  let p (n : ℕ) := ∑ j ∈ Finset.range n, Digits.term j
  have h (n : ℕ) (hn : m ≤ n) : 0 ≤ p n - p m ∧ p n - p m ≤ F m - F n := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have he : p (n+1) = p n + Digits.term n := Finset.sum_range_succ _ _
      have hp : 0 ≤ Digits.term n := by unfold Digits.term; positivity
      constructor <;> linarith [from_next n (hm.trans hn)]
  have ht : Tendsto (fun n => p n-p m) atTop (𝓝 (Digits.zetaThree - p m)) :=
    Digits.series_summable.hasSum.tendsto_sum_nat.sub_const _
  refine ⟨ge_of_tendsto ht (eventually_atTop.2 ⟨m,fun n hn => (h n hn).1⟩),
    le_of_tendsto ht (eventually_atTop.2 ⟨m,fun n hn => ?_⟩)⟩
  exact (h n hn).2.trans (sub_le_self _ (by unfold F; positivity))

private theorem reflected (L : ℝ) {n j k : ℕ} (he : j+1+(k+1) = n) :
    kernel L n j = kernel L n k := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : (j:ℝ)+1 + (k+1) = n := by exact_mod_cast he
  have hq : π * ((j:ℝ)+1) / n = π - π * ((k:ℝ)+1) / n := by
    field_simp
    linarith
  rw [kernel,kernel,hq,Real.sin_pi_sub]

theorem pairing (L : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    trace L n = 2 * (∑ j ∈ Finset.range (count n), kernel L n j) + mid L n := by
  let m := count n
  have hm : m = (n-1)/2 := rfl
  have hh (a : ℕ) (ha : a + m = n-1) :
      ∑ j ∈ Finset.range m, kernel L n (a+j) = ∑ j ∈ Finset.range m, kernel L n j := by
    rw [← Finset.sum_range_reflect (kernel L n) m]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    exact reflected L (by omega)
  change (∑ j ∈ Finset.range (n-1), kernel L n j) = 2*(∑ j ∈ Finset.range m, kernel L n j) + _
  unfold mid
  split
  · have he : m+1 + m = n-1 := by omega
    have hmid : kernel L n m = L^3/(8*(n:ℝ)^3) := by
      have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h : 2*((m:ℝ)+1) = n := by exact_mod_cast (show 2*(m+1) = n by omega)
      have hq : π*((m:ℝ)+1)/n = π/2 := by field_simp; linarith
      rw [kernel,hq,Real.sin_pi_div_two]
      ring
    rw [← he, Finset.sum_range_add,hh _ he,Finset.sum_range_succ,hmid]
    ring
  · have he : m + m = n-1 := by omega
    rw [← he, Finset.sum_range_add,hh _ he]
    ring

def bound (L : ℝ) (n : ℕ) :=
  scale L n * harmonic (count n) + factor L * (1 / (2*(count n:ℝ)^2)) + mid L n

theorem finite_error {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 3 ≤ n) :
    |trace L n - factor L * Digits.zetaThree| ≤ bound L n := by
  have ht := tail (count n) (by unfold count; omega)
  have hf : 0 ≤ factor L := by unfold factor; positivity
  have hu := mul_le_mul_of_nonneg_left ht.2 hf
  have hl := mul_nonneg hf ht.1
  have hm : 0 ≤ mid L n := by unfold mid; split <;> positivity
  have hp : 0 ≤ ∑ j ∈ Finset.range (count n), (2*kernel L n j - factor L*Digits.term j) :=
    Finset.sum_nonneg fun _ hj => (mode_bound (Finset.mem_range.mp hj) hL).1
  have hq : (∑ j ∈ Finset.range (count n), (2*kernel L n j - factor L*Digits.term j)) ≤
      ∑ j ∈ Finset.range (count n), scale L n * (1/((j:ℝ)+1)) :=
    Finset.sum_le_sum fun _ hj => (mode_bound (Finset.mem_range.mp hj) hL).2
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hp hq
  rw [pairing L hn,bound,harmonic,abs_le]
  constructor <;> linarith only [hl,hu,hm,hp,hq]

theorem harmonic_le (m : ℕ) : harmonic m ≤ (m:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range m, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_self (by norm_num) (by simp)
    _ = _ := by simp

private def coarse (L : ℝ) (n : ℕ) :=
  L^3*π^2/64 * (n:ℝ)⁻¹ + factor L/2 * ((count n:ℝ)⁻¹)^2 + L^3/8 * ((n:ℝ)⁻¹)^3

private theorem majorant {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 3 ≤ n) :
    bound L n ≤ coarse L n := by
  have h : harmonic (count n) ≤ (n:ℝ) :=
    (harmonic_le _).trans (by exact_mod_cast (show count n ≤ n by unfold count; omega))
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hu : mid L n ≤ L^3/(8*(n:ℝ)^3) := by unfold mid; split <;> first | exact le_rfl | positivity
  calc
    _ ≤ scale L n * n + factor L * (1/(2*(count n:ℝ)^2)) + L^3/(8*(n:ℝ)^3) :=
      add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left h
        (by unfold scale; positivity)) _) hu
    _ = _ := by
      have hm : 0 < (count n:ℝ) := by exact_mod_cast (show 0 < count n by unfold count; omega)
      unfold scale coarse
      field_simp

theorem limit {L : ℝ} (hL : 0 < L) :
    Tendsto (trace L) atTop (𝓝 (L^3 * Digits.zetaThree / (4*π^3))) := by
  have hm : Tendsto count atTop atTop := by
    refine tendsto_atTop.2 fun m => eventually_atTop.2 ⟨2*m+1,fun n hn => ?_⟩
    unfold count
    omega
  have hn : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hc : Tendsto (coarse L) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0),
      mul_zero,add_zero] using!
      (((hn.const_mul (L^3*π^2/64)).add (((hn.comp hm).pow 2).const_mul (factor L/2))).add
        ((hn.pow 3).const_mul (L^3/8)))
  rw [show L^3 * Digits.zetaThree / (4*π^3) = factor L * Digits.zetaThree by unfold factor; ring,
    tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop 3] with n hn'
    rw [Real.norm_eq_abs]
    exact (finite_error hL hn').trans (majorant hL hn')

def eigenvalue (L : ℝ) (n k : ℕ) :=
  (2*(n:ℝ)/L)^2 * Real.sin (π*k/(n:ℝ))^2

theorem trace_spectrum {L : ℝ} (hL : 0 < L) (n : ℕ) :
    trace L n = ∑ j ∈ Finset.range (n-1), ((Real.sqrt (eigenvalue L n (j+1)))⁻¹)^3 := by
  apply Finset.sum_congr rfl
  intro j hj
  have ht := Finset.mem_range.mp hj
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk : (j:ℝ)+1 < n := by exact_mod_cast (show j+1 < n by omega)
  have hs : 0 < Real.sin (π*((j:ℝ)+1)/n) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hn]
    exact mul_lt_mul_of_pos_left hk Real.pi_pos
  rw [kernel,eigenvalue,← mul_pow]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  field_simp

end TriOctagon.RingEstimate
