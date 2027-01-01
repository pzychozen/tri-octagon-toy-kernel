import TriOctagon.SRGLevelRank
import TriOctagon.SRGClosest
import Mathlib.Algebra.Order.Floor.Semiring

/-! Counting levels independently of whether the first shared height is integral.
Sort each index pair, retain the smaller index as row number, and bound the
number of columns by an integer quotient. Duplicate products only reduce the rank. -/
noncomputable section
namespace TriOctagon.LargeSpan
open SRGHilbert SRGShared SRGClosest SRGLevelRank Finset

variable {k s m n M : ℕ} {h : ℝ}

def pairs (s M : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range s).sigma fun i => Icc 1 (M / (i+1))

def read (k : ℕ) (p : Σ _ : ℕ, ℕ) :=
  Real.sqrt ((term k (p.1+1) * term k p.2 : ℕ) : ℝ)

theorem count_pairs (s M : ℕ) :
    (pairs s M).card = ∑ i ∈ range s, M/(i+1) := by
  simp [pairs,card_sigma,Nat.card_Icc]

theorem harmonic (M : ℕ) (hs : 4 ≤ s) :
    60 * (∑ i ∈ range s, M/(i+1)) ≤ M * (12*s + 77) := by
  induction s, hs using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
    omega
  | succ s hs ih =>
    rw [sum_range_succ,mul_add]
    have h : 5*(M/(s+1)) ≤ M :=
      (Nat.mul_le_mul_right _ (show 5 ≤ s+1 by omega)).trans (Nat.mul_div_le _ _)
    nlinarith only [ih,h]

theorem sorted_read {t : ℝ} (hk : 0 < k) (hm : 0 < m) (hmn : m ≤ n)
    (eq : Real.sqrt ((term k m * term k n : ℕ) : ℝ) = t)
    (le : t ≤ h) (cap : h^2 ≤ (k:ℝ)^2 * M) :
    t ∈ read k '' (↑(pairs ⌊h/k⌋₊ M) : Set (Σ _ : ℕ, ℕ)) := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast hk
  have lo : (k*m:ℕ) ≤ term k m := by unfold term; omega
  have hi : (k*n:ℕ) ≤ term k n := by unfold term; omega
  have b₀ := (Real.sqrt_le_iff.mp (eq.le.trans le))
  have b₁ : ((k^2 * (m*n):ℕ):ℝ) ≤ h^2 := by
    refine le_trans ?_ b₀.2
    exact_mod_cast (show k^2*(m*n) ≤ term k m * term k n by
      rw [show k^2*(m*n) = k*m*(k*n) by ring]
      exact Nat.mul_le_mul lo hi)
  have bound : m*n ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
    exact_mod_cast (b₁.trans cap)
  have b₂ : (((k*m:ℕ):ℝ))^2 ≤ h^2 := by
    refine le_trans ?_ b₁
    exact_mod_cast (show (k*m)^2 ≤ k^2*(m*n) by
      rw [mul_pow,sq m]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmn))
  have ms : m ≤ ⌊h/k⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ pk).mpr
    rw [mul_comm,← Nat.cast_mul]
    exact le_of_sq_le_sq b₂ b₀.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine ⟨⟨i,n⟩,?_,eq⟩
  exact mem_sigma.mpr ⟨mem_range.mpr ms,mem_Icc.mpr
    ⟨hm.trans_le hmn,(Nat.le_div_iff_mul_le hm).mpr ((mul_comm n i.succ).trans_le bound)⟩⟩

theorem covered (hk : 0 < k) (cap : h^2 ≤ (k:ℝ)^2 * M) :
    Levels k h ⊆ read k '' (↑(pairs ⌊h/k⌋₊ M) : Set (Σ _ : ℕ, ℕ)) := by
  rintro t ⟨_,le,⟨a,b⟩,⟨ha,m,ea⟩,⟨hb,n,eb⟩,eq⟩
  change Real.sqrt ((a*b:ℕ):ℝ) = t at eq
  change a = 1+k*m at ea
  change b = 1+k*n at eb
  subst a b
  have hm : 0 < m := by by_contra! f; rw [show m = 0 by omega,mul_zero] at ha; omega
  have hn : 0 < n := by by_contra! f; rw [show n = 0 by omega,mul_zero] at hb; omega
  rcases Nat.le_total m n with mn|nm
  · exact sorted_read hk hm mn eq le cap
  · rw [mul_comm (1+k*m)] at eq
    exact sorted_read hk hn nm eq le cap

theorem rank_sum (hk : 0 < k) (cap : h^2 ≤ (k:ℝ)^2 * M) :
    (Levels k h).ncard ≤ ∑ i ∈ range ⌊h/k⌋₊, M/(i+1) := by
  have fin := (pairs ⌊h/k⌋₊ M).finite_toSet
  refine (Set.ncard_le_ncard (covered hk cap) (fin.image _)).trans ?_
  exact (Set.ncard_image_le fin).trans (by rw [Set.ncard_coe_finset,count_pairs])

theorem lower (hk : 35 ≤ k) (sh : Shared k h) : 7 * (k:ℝ) + 1 ≤ h := by
  have u : 35 ≤ (k:ℝ) := by exact_mod_cast hk
  have v : (6:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := by
    apply Real.le_sqrt (by norm_num) (by positivity) |>.mpr
    linarith
  apply le_trans _ (shared_lower (by omega) sh)
  unfold bound
  linarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem upper (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    h^2 ≤ (k:ℝ)^2 * ((2*k+6 : ℕ):ℝ) := by
  have a := lower hk first.1
  have b := first.2 (shared_at (by omega : 1 < k) (one_mul (k+1)))
  have lo : 0 ≤ h := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have g := pow_le_pow_left₀ lo b 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at g
  refine g.trans ?_
  unfold firstSq
  push_cast
  have u : 35 ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k : 0 ≤ (k:ℝ))]

theorem row_count (hk : 35 ≤ k) (sh : Shared k h) : 7 ≤ ⌊h/k⌋₊ := by
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply Nat.le_floor
  rw [le_div_iff₀ pk]
  push_cast
  linarith only [lower hk sh]

theorem rank_bound (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    60 * (Levels k h).ncard ≤ (2*k+6) * (12*⌊h/k⌋₊ + 77) := by
  have hs := row_count hk first.1
  have hcap := rank_sum (by omega : 0 < k) (upper hk first)
  exact (Nat.mul_le_mul_left 60 hcap).trans (harmonic _ (by omega))

theorem margin (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    (38:ℝ)*k - 1026 ≤ 60*(h-(k:ℝ)-1-((Levels k h).ncard:ℝ)) := by
  let s := ⌊h/k⌋₊
  have a := rank_bound hk first
  have hs : 7 ≤ s := row_count hk first.1
  have step : 60*((Levels k h).ncard + k+1) + 38*k ≤ 60*(s*k) + 1026 := by
    change 60 * (Levels k h).ncard ≤ (2*k+6)*(12*s + 77) at a
    have aux' : 7*k + 2*s ≤ s*k + 14 := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hs
      nlinarith [Nat.mul_le_mul_right u (show 2 ≤ k by omega)]
    nlinarith only [a,aux']
  have g : 60*((Levels k h).ncard + (k:ℝ)+1) + 38*k ≤ 60*((s:ℝ)*k) + 1026 := by
    exact_mod_cast step
  have pk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have lo : 0 ≤ h := by linarith [lower hk first.1]
  have sc : (s:ℝ)*k ≤ h := (le_div_iff₀ pk).mp (Nat.floor_le (div_nonneg lo pk.le))
  linarith only [g,sc]

theorem strict (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    (k:ℝ)+1+((Levels k h).ncard:ℝ) < h := by
  have u : 35 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith only [margin hk first,u]

theorem no_match {k : ℕ} {h : ℝ} (hk : 35 ≤ k)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    h ≠ (k:ℝ)+1+((Levels k h).ncard:ℝ) := (strict hk first).ne'

end TriOctagon.LargeSpan
