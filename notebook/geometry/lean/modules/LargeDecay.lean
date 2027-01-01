import LargeSpan
import Mathlib.Data.Nat.Log
import Mathlib.Topology.Order.Basic

/-! The count of distinct levels is eventually negligible compared with the
span from the first attainable height to the first shared one. All estimates
hold for real first heights, independent of the factorization of k+1. -/
noncomputable section
namespace TriOctagon.LargeDecay
open SRGShared SRGLevelRank LargeSpan Finset Filter Topology

variable {s k m : ℕ} {h : ℝ}

def span (k : ℕ) (h : ℝ) := h - ((k:ℝ) + 1)

def ratio (k : ℕ) (h : ℝ) :=
  ((Levels k h).ncard : ℝ) / span k h

theorem cut (M s m : ℕ) :
    m * (∑ i ∈ range s, M/(i+1)) ≤ (s + m^2) * M := by
  have small (t : ℕ) (ht : t ≤ m) :
      m * (∑ i ∈ range t, M/(i+1)) ≤ (t + m^2) * M := by
    have b : (∑ i ∈ range t, M/(i+1)) ≤ t * M := by
      calc
        _ ≤ ∑ _i ∈ range t, M := sum_le_sum (fun i _ => Nat.div_le_self M (i+1))
        _ = _ := by simp
    refine (Nat.mul_le_mul_left m b).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right M (by nlinarith)
  rcases Nat.le_total s m with h|h
  · exact small s h
  induction s,h using Nat.le_induction with
  | base => exact small _ le_rfl
  | succ s hs ih =>
    have c : m * (M/(s+1)) ≤ M :=
      (Nat.mul_le_mul_right _ (show m ≤ s+1 by omega)).trans (Nat.mul_div_le _ _)
    rw [sum_range_succ,mul_add]
    nlinarith only [c,ih]

theorem span_lower (hk : 35 ≤ k) (sh : Shared k h) :
    (k:ℝ) * Real.sqrt ((k:ℝ)+1) ≤ span k h := by
  unfold span
  have g := shared_lower (by omega : 1 < k) sh
  unfold bound at g
  linarith only [g]

theorem span_pos (hk : 35 ≤ k) (sh : Shared k h) : 0 < span k h := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  exact lt_of_lt_of_le (by positivity) (span_lower hk sh)

theorem scaled (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h)
    (hm : m^4 ≤ k) : (m:ℝ) * (Levels k h).ncard ≤ 7 * span k h := by
  let s := ⌊h/k⌋₊
  have a : m * (Levels k h).ncard ≤ (s + m^2)*(3*k) :=
    (Nat.mul_le_mul_left m (rank_sum (by omega : 0 < k) (upper hk first))).trans
      ((cut (2*k+6) s m).trans (Nat.mul_le_mul_left _ (by omega)))
  have a' : (m:ℝ) * (Levels k h).ncard ≤ ((s:ℝ)+(m:ℝ)^2)*(3*k) := by exact_mod_cast a
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hl := lower hk first.1
  have h0 : 0 ≤ h := by linarith
  have hs : (s:ℝ)*k ≤ h := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg h0 hp.le))
  have root : (m:ℝ)^2 ≤ Real.sqrt ((k:ℝ)+1) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [← pow_mul,show (2:ℕ)*2=4 by decide]
    have hm' : (m:ℝ)^4 ≤ k := by exact_mod_cast hm
    linarith
  have aux := (mul_le_mul_of_nonneg_left root hp.le).trans (span_lower hk first.1)
  have hk' : 35 ≤ (k:ℝ) := by exact_mod_cast hk
  unfold span at *
  linarith only [a',hl,hs,aux,hk']

theorem ratio_bound (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h)
    (hm : m^4 ≤ k) (pos : 0 < m) : ratio k h ≤ 7 / (m:ℝ) := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast pos
  rw [ratio,div_le_div_iff₀ (span_pos hk first.1) mp,mul_comm]
  exact scaled hk first hm

theorem rank_fraction (H : ℕ → ℝ)
    (hf : ∀ k : ℕ, 35 ≤ k → IsLeast {z : ℝ | Shared k z} (H k)) :
    Tendsto (fun k => ratio k (H k)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [eventually_ge_atTop 35] with k hk
    exact hx.trans_le (div_nonneg (Nat.cast_nonneg _) (span_pos hk (hf k hk).1).le)
  · intro x hx
    obtain ⟨m,hm⟩ := exists_nat_gt (7/x)
    have mp : 0 < (m:ℝ) := lt_trans (by positivity) hm
    have bound : 7 / (m:ℝ) < x := by
      rw [div_lt_iff₀ mp,mul_comm]
      exact (div_lt_iff₀ hx).mp hm
    filter_upwards [eventually_ge_atTop 35,eventually_ge_atTop (m^4)] with k hk hk'
    exact (ratio_bound hk (hf k hk) hk' (by exact_mod_cast mp)).trans_lt bound

/-- Each doubling contributes at most M more pairs of indices. -/
theorem dyadic (M j : ℕ) :
    (∑ i ∈ range (2^j-1), M/(i+1)) ≤ j*M := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < (2:ℕ)^j := by positivity
    rw [pow_succ,show 2^j*2-1=(2^j-1)+2^j by omega,sum_range_add,Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    calc
      _ ≤ ∑ _i ∈ range (2^j), M / 2^j := by
        apply sum_le_sum
        intro i _
        rw [Nat.le_div_iff_mul_le hp]
        exact (Nat.mul_le_mul_left _ (show 2^j ≤ 2^j-1+i+1 by omega)).trans
          (Nat.div_mul_le_self _ _)
      _ = 2^j * (M/2^j) := by simp
      _ ≤ M := Nat.mul_div_le _ _

theorem dyadic_sum (M s : ℕ) :
    (∑ i ∈ range s, M/(i+1)) ≤ (Nat.log 2 s + 1) * M := by
  have lt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  have hs : s ≤ 2^(Nat.log 2 s + 1)-1 := by omega
  exact (sum_le_sum_of_subset (range_mono hs)).trans (dyadic M _)

theorem logarithmic (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    (Levels k h).ncard ≤ (Nat.log 2 ⌊h/k⌋₊ + 1) * (2*k+6) :=
  (rank_sum (by omega : 0 < k) (upper hk first)).trans (dyadic_sum _ _)

theorem upper_by_step (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    (Levels k h).ncard ≤ (Nat.log 2 k + 1) * (2*k+6) := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have a := upper hk first
  have b : ((2*k+6:ℕ):ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast (show 2*k+6 ≤ k^2 by nlinarith)
  have hsq : h ≤ (k:ℝ)*k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact a.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))
  have hh : 0 ≤ h := by linarith [lower hk first.1]
  have hs : ⌊h/k⌋₊ ≤ k := by
    exact_mod_cast (Nat.floor_le (div_nonneg hh hp.le)).trans ((div_le_iff₀ hp).mpr hsq)
  exact (logarithmic hk first).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.log_mono_right hs) 1))

def firstRow (k n : ℕ) := Real.sqrt (((k+1)*term k n : ℕ):ℝ)

theorem row_inj (hk : 0 < k) : Function.Injective (firstRow k) := by
  intro x y he
  have eq : (k+1)*term k x = (k+1)*term k y :=
    Nat.cast_injective ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp he)
  unfold term at eq
  exact Nat.eq_of_mul_eq_mul_left hk
    (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega : 0 < k+1) eq))

theorem row_le (hk : 35 ≤ k) (sh : Shared k h) {n : ℕ} (hn : n ≤ k+1) :
    firstRow k n ≤ h := by
  have ha : 0 ≤ h := by linarith [lower hk sh,(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
  have hq : 0 ≤ (k:ℝ)+1 := by positivity
  have hb := shared_lower (by omega : 1 < k) sh
  unfold bound at hb
  apply Real.sqrt_le_iff.mpr
  refine ⟨ha,?_⟩
  have h0 : (k+1) * term k n ≤ (k+1) * term k (k+1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left k hn) _)
  refine (Nat.cast_le.mpr h0).trans ?_
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hb 2)
  unfold term
  push_cast
  rw [add_sq,mul_pow,Real.sq_sqrt hq]
  nlinarith only [show (0:ℝ) ≤ 2*((k:ℝ)+1)*(k*Real.sqrt ((k:ℝ)+1)) by positivity]

theorem rank_lower (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    k+1 ≤ (Levels k h).ncard := by
  have hp : 0 < k := by omega
  have sub : firstRow k '' (↑(Icc 1 (k+1)) : Set ℕ) ⊆ Levels k h := by
    rintro _ ⟨n,hn,rfl⟩
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    have ht : 1 < term k n := by
      unfold term
      have := Nat.mul_pos hp lo
      omega
    have ab : 0 < (k+1)*term k n := Nat.mul_pos (by omega) (by omega)
    exact ⟨Real.sqrt_pos.mpr (by exact_mod_cast ab),row_le hk first.1 hi,
      (k+1,term k n),⟨by omega,1,by omega⟩,⟨ht,n,rfl⟩,rfl⟩
  have fin := Set.Finite.subset
    (((pairs _ _).finite_toSet).image _) (covered hp (upper hk first))
  have bound := Set.ncard_le_ncard sub fin
  rw [Set.ncard_image_of_injective _ (row_inj hp),Set.ncard_coe_finset,Nat.card_Icc] at bound
  omega

end TriOctagon.LargeDecay
