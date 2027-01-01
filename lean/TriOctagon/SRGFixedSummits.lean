module

public import TriOctagon.SRGLevelRank
public import TriOctagon.SRGClosest

/-!
# The cut at the third apex with a fixed fourth-apex endpoint

The rank at the fourth apex need not be the rank at the first shared
height. Exactly two steps yield twelve levels on each side of this cut.
-/

@[expose] public section
namespace TriOctagon.SRGFixedSummits
open TriOctagon.SRGLevelRank TriOctagon.SRGClosest TriOctagon.SRGShared
open Finset

variable {k s m n a b : ℕ}

private theorem no_pulse (hw : s^2 < k+2*s) (hm : 0 < m) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hi : a*b ≤ s^2)
    (lt : m*n < a*b) (eq : m+n+k*(m*n) = a+b+k*(a*b)) : False := by
  have pulse := Nat.mul_le_mul_left k (show m*n+1 ≤ a*b from lt)
  rw [mul_add,mul_one] at pulse
  have lo : m+n ≤ m*n+1 := by nlinarith
  have high : a+b+k ≤ a*b := by omega
  have size : a+b ≤ 2*s := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le size
  have cmp : (a+b)^2 + 8*s ≤ (2*s)^2 + 4*(a+b) := by
    rw [show 8*s = 4*(2*s) by ring,hd]
    nlinarith [Nat.mul_le_mul_left d (show 2 ≤ a+b by omega)]
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem unique_through_summit (hk : 0 < k) (hw : s^2 < k+2*s)
    (hm : 0 < m) (mn : m ≤ n) (hp : m*n ≤ s^2)
    (ha : 0 < a) (ab : a ≤ b) (hq : a*b ≤ s^2)
    (eq : term k m * term k n = term k a * term k b) : m=a ∧ n=b := by
  have e : m+n+k*(m*n) = a+b+k*(a*b) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    unfold term at eq
    nlinarith only [eq]
  have hn := hm.trans_le mn
  have hb := ha.trans_le ab
  rcases lt_trichotomy (m*n) (a*b) with lt|same|gt
  · exact (no_pulse hw hm hn ha hb hq lt e).elim
  · rw [same] at e
    have h := pair_unique (show m+n = a+b by omega) same
    omega
  · exact (no_pulse hw ha hb hm hn hp gt e.symm).elim

/-- At a summit strictly below the spacing threshold, the apex contributes
one more level than the strict index grid. -/
theorem fixed_rank (hk : 0 < k) (hs : 0 < s) (hw : s^2 < k+2*s) :
    (Levels k (term k s : ℝ)).ncard = D s + 1 := by
  have inj : Set.InjOn (value k) ↑(grid s) := by
    rintro ⟨m,n⟩ h ⟨a,b⟩ g eq
    obtain ⟨hm,mn,hp⟩ := mem_grid.mp h
    obtain ⟨ha,ab,hq⟩ := mem_grid.mp g
    obtain ⟨rfl,rfl⟩ := unique_through_summit hk hw hm mn hp.le ha ab hq.le eq
    rfl
  have fresh : term k s ^ 2 ∉ (grid s).image (value k) := by
    intro h
    obtain ⟨⟨m,n⟩,g,hv⟩ := mem_image.mp h
    obtain ⟨hm,mn,hp⟩ := mem_grid.mp g
    rw [sq (term _ _)] at hv
    obtain ⟨rfl,rfl⟩ := unique_through_summit hk hw hm mn hp.le
      hs le_rfl (by rw [sq]) hv
    nlinarith
  rw [levels_card hk,products_grid hk hs hw.le,
      card_insert_of_notMem fresh,card_image_of_injOn inj,grid_card]

theorem third_rank (hk : 3 < k) : (Levels k (term k 3 : ℝ)).ncard = 12 := by
  rw [fixed_rank (by omega : 0 < k) (by decide) (by norm_num; omega)]
  decide

theorem fourth_rank (hk : 8 < k) : (Levels k (term k 4 : ℝ)).ncard = 25 := by
  rw [fixed_rank (by omega : 0 < k) (by decide) (by norm_num; omega)]
  decide

private theorem upper_count (hk : 0 < k) :
    (Levels k (term k 4 : ℝ) \ Levels k (term k 3 : ℝ)).ncard =
      (Levels k (term k 4 : ℝ)).ncard - (Levels k (term k 3 : ℝ)).ncard := by
  have sub : Levels k (term k 3 : ℝ) ⊆ Levels k (term k 4 : ℝ) := by
    rintro h ⟨pos,le,x⟩
    refine ⟨pos,le.trans ?_,x⟩
    rw [Nat.cast_le]
    unfold term
    omega
  exact Set.ncard_sdiff sub (levels_finite hk 3)

theorem upper_rank (hk : 8 < k) :
    (Levels k (term k 4 : ℝ) \ Levels k (term k 3 : ℝ)).ncard = 13 := by
  rw [upper_count (by omega),fourth_rank hk,third_rank (by omega)]

/-- Twelve levels on each side of the fixed third-apex cut is a two-step
phenomenon. The six-step case has no collision through the fourth apex. -/
theorem fixed_cut_iff (hk : 1 < k) :
    ((Levels k (term k 3 : ℝ)).ncard = 12 ∧
      (Levels k (term k 4 : ℝ) \ Levels k (term k 3 : ℝ)).ncard = 12) ↔
      k = 6 ∨ k = 8 := by
  by_cases large : 8 < k
  · rw [upper_rank large]
    omega
  · have le : k ≤ 8 := by omega
    have pos : 0 < k := by omega
    rw [upper_count pos,levels_card pos,levels_card pos]
    interval_cases k <;> decide

theorem six_control :
    IsLeast {h : ℝ | Shared 6 h} (7 * Real.sqrt 13) ∧
    (term 6 4 : ℝ) < 7 * Real.sqrt 13 := by
  have hp : Nat.Prime (6+1) := by decide
  have q : Real.sqrt (↑((6+1)^2 * (2*6+1) : ℕ)) = 7 * Real.sqrt 13 := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
    norm_num
  refine ⟨q ▸ prime_first (by decide : 1 < 6) hp,?_⟩
  rw [←q,Real.lt_sqrt (Nat.cast_nonneg _)]
  norm_num [term]

/-- The first new level after the fourth apex at step six is shared. -/
theorem six_next :
    Levels 6 (7 * Real.sqrt 13) = insert (7 * Real.sqrt 13) (Levels 6 (term 6 4 : ℝ)) := by
  have root : 7 * Real.sqrt 13 = Real.sqrt (↑(637 : ℕ)) := by
    rw [show (637 : ℕ) = 7^2 * 13 by decide,Nat.cast_mul,Nat.cast_pow,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
    norm_num
  have gap : (products 6 5).filter (fun q => 625 < q ∧ q < 637) = ∅ := by decide
  ext h
  rw [Set.mem_insert_iff]
  constructor
  · rintro ⟨pos,le,⟨a,b⟩,ha,hb,eq⟩
    change Real.sqrt (↑(a*b : ℕ)) = h at eq
    rcases le.eq_or_lt with e|lt
    · exact Or.inl e
    right
    refine ⟨pos,?_,⟨a,b⟩,ha,hb,eq⟩
    rw [←eq,root,Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _),Nat.cast_lt] at lt
    have q : a*b ∈ products 6 5 := (mem_products (by decide : 0 < 6)).2
      ⟨lt.le.trans (by decide),a,b,ha,hb,rfl⟩
    have hi : a*b ≤ 625 := by
      by_contra! lo
      have hit : a*b ∈ (products 6 5).filter (fun z => 625 < z ∧ z < 637) :=
        mem_filter.mpr ⟨q,lo,lt⟩
      rw [gap] at hit
      exact notMem_empty _ hit
    rw [←eq,Real.sqrt_le_iff,← Nat.cast_pow,Nat.cast_le]
    exact ⟨Nat.cast_nonneg _,hi⟩
  · rintro (rfl|⟨pos,le,ne⟩)
    · obtain ⟨a,b,_,_,ab,_⟩ := six_control.1.1
      exact ⟨(Nat.cast_nonneg _).trans_lt six_control.2,le_rfl,⟨a,b⟩,ab⟩
    · exact ⟨pos,le.trans six_control.2.le,ne⟩

theorem six_first_rank : (Levels 6 (7 * Real.sqrt 13)).ncard = 25 := by
  have ne : 7 * Real.sqrt 13 ∉ Levels 6 (term 6 4 : ℝ) :=
    fun h => six_control.2.not_ge h.2.1
  rw [six_next,Set.ncard_insert_of_notMem ne (levels_finite (by decide) _),
    levels_card (by decide : 0 < 6)]
  decide

private theorem rank_filter {q : ℕ} (hk : 0 < k) (le : q ≤ term k s ^ 2) :
    (Levels k (Real.sqrt (q : ℝ))).ncard = ((products k s).filter (· ≤ q)).card := by
  have eq : Levels k (Real.sqrt (q : ℝ)) =
      (fun z : ℕ => Real.sqrt (z : ℝ)) '' (↑((products k s).filter (· ≤ q)) : Set ℕ) := by
    ext h
    constructor
    · rintro ⟨_,lo,⟨a,b⟩,ha,hb,he⟩
      change Real.sqrt (↑(a*b : ℕ)) = h at he
      rw [←he,Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _),Nat.cast_le] at lo
      exact ⟨a*b,mem_filter.mpr ⟨(mem_products hk).2 ⟨lo.trans le,a,b,ha,hb,rfl⟩,lo⟩,he⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨mem,hi⟩ := mem_filter.mp hz
      obtain ⟨_,a,b,ha,hb,rfl⟩ := (mem_products hk).1 mem
      have pos : 0 < a*b := Nat.mul_pos (by have := ha.1; omega) (by have := hb.1; omega)
      exact ⟨Real.sqrt_pos.mpr (by exact_mod_cast pos),Real.sqrt_le_sqrt (by exact_mod_cast hi),
        ⟨a,b⟩,ha,hb,rfl⟩
  have inj : Function.Injective (fun z : ℕ => Real.sqrt (z : ℝ)) := by
    intro x y h
    exact Nat.cast_injective ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp h)
  rw [eq,Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]

private theorem bounded_levels (hk : 0 < k) (h : ℝ) : (Levels k h).Finite := by
  obtain ⟨s,hs⟩ := exists_nat_gt h
  have le : s ≤ term k s := by
    unfold term
    have := Nat.le_mul_of_pos_left s hk
    omega
  apply (levels_finite hk s).subset
  rintro h' ⟨pos,low,mem⟩
  exact ⟨pos,low.trans (hs.le.trans (Nat.cast_le.mpr le)),mem⟩

theorem beyond_fourth {h : ℝ} (hk : 8 < k) (shared : Shared k h) :
    (term k 4 : ℝ) < h ∧ 25 ≤ (Levels k h).ncard := by
  have l := shared_lower (by omega : 1 < k) shared
  have root : (3:ℝ) < Real.sqrt ((k:ℝ)+1) := by
    rw [Real.lt_sqrt (by norm_num)]
    have kh : (8:ℝ) < k := by exact_mod_cast hk
    linarith
  have m : (term k 4 : ℝ) < h := by
    apply lt_of_lt_of_le _ l
    unfold term bound
    push_cast
    nlinarith [show (0:ℝ) < k by exact_mod_cast (by omega : 0 < k)]
  refine ⟨m,?_⟩
  rw [←fourth_rank hk]
  apply Set.ncard_le_ncard _ (bounded_levels (by omega) h)
  rintro z ⟨pos,le,mem⟩
  exact ⟨pos,le.trans m.le,mem⟩

/-- Exact small-step ranks. Each finite filter cuts off at the corresponding
first product, with a containing apex supplied independently. -/
theorem small_first_rank {h : ℝ} (hk : 1 < k) (hi : k ≤ 8)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    (Levels k h).ncard = match (generalizing := false) k with
      | 2 => 9
      | 3 => 11
      | 4 => 17
      | 5 => 16
      | 6 => 25
      | 7 => 22
      | _ => 24 := by
  interval_cases k
  · rw [first.unique (prime_first hk (by decide)),
      rank_filter (by decide : 0 < 2) (s := 3) (by decide)]
    decide
  · rw [first.unique (square_least hk (by decide : 3+1=2^2))]
    change (Levels 3 (term 3 3 : ℝ)).ncard = 11
    rw [levels_card (by decide : 0 < 3)]
    decide
  · rw [first.unique (prime_first hk (by decide)),
      rank_filter (by decide : 0 < 4) (s := 4) (by decide)]
    decide
  · have hc : Closest 5 2 3 := by
      refine ⟨by decide,?_⟩
      intro x y p
      by_contra! hn
      nlinarith [sq_nonneg ((x:ℤ)-y),Nat.mul_le_mul
        (show x+y ≤ 4 by omega) (show x+y ≤ 4 by omega)]
    rw [first.unique (first_least hk hc),
      rank_filter (by decide : 0 < 5) (s := 4) (by decide)]
    decide
  · rw [first.unique six_control.1]
    exact six_first_rank
  · have hc : Closest 7 2 4 := by
      refine ⟨by decide,?_⟩
      intro x y p
      by_contra! hn
      nlinarith [sq_nonneg ((x:ℤ)-y),Nat.mul_le_mul
        (show x+y ≤ 5 by omega) (show x+y ≤ 5 by omega)]
    rw [first.unique (first_least hk hc),
      rank_filter (by decide : 0 < 7) (s := 4) (by decide)]
    decide
  · rw [first.unique eight_least]
    exact rank_eight

/-- Rank 24 at the first shared height singles out step eight even without
the square assumption on the step plus one. -/
theorem first_rank_24_iff {h : ℝ} (hk : 1 < k)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    (Levels k h).ncard = 24 ↔ k = 8 := by
  rcases le_or_gt k 8 with hi|hi
  · rw [small_first_rank hk hi first]
    interval_cases k <;> decide
  · have bound := (beyond_fourth hi first.1).2
    omega

end TriOctagon.SRGFixedSummits
