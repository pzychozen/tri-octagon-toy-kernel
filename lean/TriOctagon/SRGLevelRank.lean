module

public import TriOctagon.SRGHilbert
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Distinct levels in a split-diameter lattice

All levels are real. Enumerate their squares as natural products and pass
back through the injective nonnegative square root. The proof of the rank
inequality uses a uniform bound from the first row and the remaining rows.
A separate direct injection makes the exact floor sum available at two
successive apexes, independently of the shared-height lower bound.
-/

@[expose] public section
namespace TriOctagon.SRGLevelRank
open TriOctagon.SRGHilbert
open Finset

def Levels (k : ℕ) (b : ℝ) : Set ℝ :=
  {h | 0 < h ∧ h ≤ b ∧ (fiber k h).Nonempty}

noncomputable def N (t : ℕ) : ℕ := (Levels (t^2 - 1) ((1 + (t^2 - 1)*(t+1) : ℕ) : ℝ)).ncard

def term (k i : ℕ) : ℕ := 1 + k*i

def row (k s m : ℕ) : Finset ℕ :=
  ((Icc m (s^2)).filter (fun n => term k m * term k n ≤ term k s ^ 2)).image (fun n => term k m * term k n)

def products (k s : ℕ) : Finset ℕ :=
  (Icc 1 s).biUnion (row k s)

variable {k s m n a b q : ℕ}

theorem product_bound (hk : 0 < k) (h : term k m * term k n ≤ term k s ^ 2) :
    m * n ≤ s^2 := by
  by_contra! g
  have hs : 2*s < m+n := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul hn hn, sq_nonneg ((m : ℤ) - n)]
  unfold term at h
  nlinarith [Nat.mul_lt_mul_of_pos_left hs hk,
    Nat.mul_lt_mul_of_pos_left g (by positivity : 0 < k^2)]

theorem size_first (k s : ℕ) : (row k s 1).card ≤ s^2 := by
  apply le_trans card_image_le
  apply le_trans (card_filter_le _ _)
  simp [Nat.card_Icc]

theorem size_later (hk : 0 < k) (hm : 2 ≤ m) : (row k s m).card ≤ s^2 / 2 := by
  apply le_trans card_image_le
  have sub : ((Icc m (s^2)).filter (fun n => term k m * term k n ≤ term k s ^ 2)) ⊆
      Icc 1 (s^2 / 2) := by
    intro n hn
    obtain ⟨h, hp⟩ := mem_filter.mp hn
    obtain ⟨lo,_⟩ := mem_Icc.mp h
    have hn' := (Nat.mul_le_mul_right n hm).trans (product_bound hk hp)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  apply le_trans (card_le_card sub)
  simp [Nat.card_Icc]

theorem size_products (hk : 0 < k) (t : ℕ) :
    2 * (products k (t+1)).card ≤ (t + 2)*(t+1)^2 := by
  have split : Icc 1 (t+1) = insert 1 (Icc 2 (t+1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have h := card_biUnion_le (s := Icc 1 (t+1)) (t := row k (t+1))
  rw [split, sum_insert (by simp)] at h
  have z : ∑ i ∈ Icc 2 (t+1), (row k (t+1) i).card ≤ t * ((t+1)^2 / 2) := by
    calc
      _ ≤ ∑ _i ∈ Icc 2 (t+1), (t+1)^2 / 2 := by
        exact sum_le_sum fun i hi => size_later hk (mem_Icc.mp hi).1
      _ = _ := by simp [Nat.card_Icc]
  rw [← split] at h
  unfold products
  have hdiv : 2 * ((t+1)^2 / 2) ≤ (t+1)^2 := by omega
  nlinarith [size_first k (t+1), Nat.mul_le_mul_left t hdiv]

private theorem sorted_product (hk : 0 < k) (hm : 0 < m) (mn : m ≤ n)
    (bound : term k m * term k n ≤ term k s ^ 2) :
    term k m * term k n ∈ products k s := by
  have hp := product_bound hk bound
  have ms : m ≤ s := by nlinarith
  have ns : n ≤ s^2 := by nlinarith
  exact mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,ms⟩,mem_image.mpr ⟨n,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨mn,ns⟩,bound⟩,rfl⟩⟩

private theorem term_nonunit (hk : 0 < k) (hm : 0 < m) : Nonunit k (term k m) :=
  ⟨by unfold term; have := Nat.mul_pos hk hm; omega,m,rfl⟩

/-- Completeness and soundness of the finite window, without a square test. -/
theorem mem_products (hk : 0 < k) : q ∈ products k s ↔
    q ≤ term k s ^ 2 ∧ ∃ a b : ℕ, Nonunit k a ∧ Nonunit k b ∧ a*b = q := by
  constructor
  · intro h
    obtain ⟨m,hm,h⟩ := mem_biUnion.mp h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hn,bound⟩ := mem_filter.mp hn
    have lo := (mem_Icc.mp hm).1
    exact ⟨bound,_,_,term_nonunit hk lo,term_nonunit hk (lo.trans (mem_Icc.mp hn).1),rfl⟩
  · rintro ⟨bound,a,b,⟨ha,m,rfl⟩,⟨hb,n,rfl⟩,rfl⟩
    have hm : 0 < m := by by_contra! e; rw [show m = 0 by omega,mul_zero] at ha; omega
    have hn : 0 < n := by by_contra! e; rw [show n = 0 by omega,mul_zero] at hb; omega
    rcases Nat.le_total m n with mn|nm
    · exact sorted_product hk hm mn bound
    · rw [mul_comm] at bound ⊢
      exact sorted_product hk hn nm bound

/-- Each product labels a unique real square root, including irrational values. -/
theorem levels_eq_image (hk : 0 < k) (s : ℕ) :
    Levels k (term k s : ℝ) =
      (fun q : ℕ => Real.sqrt (q : ℝ)) '' (↑(products k s) : Set ℕ) := by
  ext h
  constructor
  · rintro ⟨_,le,⟨a,b⟩,ha,hb,eq⟩
    change Real.sqrt (↑(a*b : ℕ)) = h at eq
    rw [← eq,Real.sqrt_le_iff] at le
    have hbnd := le.2
    exact ⟨a*b,(mem_products hk).2 ⟨by exact_mod_cast hbnd,a,b,ha,hb,rfl⟩,eq⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hle,a,b,ha,hb,rfl⟩ := (mem_products hk).1 hq
    have pos : 0 < a*b := Nat.mul_pos (by have := ha.1; omega) (by have := hb.1; omega)
    exact ⟨Real.sqrt_pos.mpr (by exact_mod_cast pos),
      Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _,by exact_mod_cast hle⟩,⟨a,b⟩,ha,hb,rfl⟩

theorem levels_finite (hk : 0 < k) (s : ℕ) : (Levels k (term k s : ℝ)).Finite := by
  rw [levels_eq_image hk]
  exact (products k s).finite_toSet.image _

theorem levels_card (hk : 0 < k) (s : ℕ) :
    (Levels k (term k s : ℝ)).ncard = (products k s).card := by
  have inj : Function.Injective (fun q : ℕ => Real.sqrt (q : ℝ)) := by
    intro a b e
    exact Nat.cast_injective (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _) |>.mp e)
  rw [levels_eq_image hk,Set.ncard_image_of_injective _ inj,Set.ncard_coe_finset]

theorem rank_eight : (Levels 8 33).ncard = 24 := by
  rw [show (33:ℝ) = (term 8 4 : ℝ) by norm_num [term],levels_card (by decide : 0 < 8)]
  decide

theorem rank_below_eight : {h : ℝ | 0 < h ∧ h < 33 ∧ (fiber 8 h).Nonempty}.ncard = 23 := by
  have hit : (33 : ℝ) ∈ Levels 8 33 := by
    refine ⟨by norm_num,le_rfl,(33,33),?_⟩
    rw [show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num,fiber_nat]
    have h : Nonunit 8 33 := ⟨by decide,4,rfl⟩
    exact ⟨h,h,rfl⟩
  have sub : ({33} : Set ℝ) ⊆ Levels 8 33 := Set.singleton_subset_iff.mpr hit
  have e : {h : ℝ | 0 < h ∧ h < 33 ∧ (fiber 8 h).Nonempty} =
      Levels 8 33 \ {33} := by
    ext h
    change (0 < h ∧ h < 33 ∧ _) ↔ (0 < h ∧ h ≤ 33 ∧ _) ∧ h ≠ 33
    rw [lt_iff_le_and_ne (a := h) (b := 33)]
    tauto
  rw [e,Set.ncard_sdiff sub (Set.finite_singleton _),rank_eight,Set.ncard_singleton]

theorem rank_as_products (t : ℕ) (ht : 2 ≤ t) : N t = (products (t^2-1) (t+1)).card :=
  levels_card (Nat.sub_pos_of_lt (by nlinarith : 1 < t^2)) _


private theorem index_le (hk : 0 < k) : term k m * term k n ≤ term k a * term k b ↔
    m+n+k*(m*n) ≤ a+b+k*(a*b) := by
  have id (x y : ℕ) : term k x * term k y = 1 + k*(x+y+k*(x*y)) := by unfold term; ring
  rw [id,id,Nat.add_le_add_iff_left,mul_le_mul_iff_right₀ hk]

/-- In this range only the diagonal point on the last product hyperbola survives. -/
theorem apex_window (hk : 0 < k) (h : s^2 ≤ k+2*s)
    (hm : 0 < m) (hn : 0 < n) :
    term k m * term k n ≤ term k s ^ 2 ↔ m*n < s^2 ∨ (m=s ∧ n=s) := by
  constructor
  · intro bound
    rcases (product_bound hk bound).eq_or_lt with eq|lt
    · right
      rw [sq] at bound eq
      rw [index_le hk,eq] at bound
      have lo : m+n ≤ 2*s := by omega
      have same : m = n := by
        have : (m+n)*(m+n) ≤ 2*s*(2*s) := Nat.mul_le_mul lo lo
        rcases lt_trichotomy m n with lt|e|lt
        · nlinarith [Nat.mul_le_mul (show m+1 ≤ n by omega) (show m+1 ≤ n by omega)]
        · exact e
        · nlinarith [Nat.mul_le_mul (show n+1 ≤ m by omega) (show n+1 ≤ m by omega)]
      subst n
      exact ⟨Nat.mul_self_inj.mp eq, Nat.mul_self_inj.mp eq⟩
    · exact Or.inl lt
  · rintro (lt|⟨rfl,rfl⟩)
    · have lo : m+n ≤ m*n+1 := by nlinarith
      rw [sq,index_le hk]
      nlinarith [Nat.mul_le_mul_left k (show m*n+1 ≤ s^2 by omega)]
    · exact le_of_eq (sq _).symm

theorem first_window {t : ℕ} (ht : 2 ≤ t) (hm : 0 < m) (hn : 0 < n) :
    term (t^2-1) m * term (t^2-1) n ≤ term (t^2-1) (t+1) ^ 2 ↔
    m*n < (t+1)^2 ∨ (m=t+1 ∧ n=t+1) :=
  apex_window (Nat.sub_pos_of_lt (by nlinarith))
    (by nlinarith [Nat.sub_add_cancel (show 1 ≤ t^2 by nlinarith)]) hm hn

theorem previous_window {t : ℕ} (ht : 2 ≤ t) (hm : 0 < m) (hn : 0 < n) :
    term (t^2-1) m * term (t^2-1) n ≤ term (t^2-1) t ^ 2 ↔
    m*n < t^2 ∨ (m=t ∧ n=t) :=
  apex_window (Nat.sub_pos_of_lt (by nlinarith)) (by omega) hm hn

def D (s : ℕ) : ℕ := ∑ i ∈ Icc 1 s, ((s^2-1)/i + 1 - i)

def grid (s : ℕ) : Finset (Σ _i : ℕ, ℕ) :=
  (Icc 1 s).sigma fun i => Icc i ((s^2-1)/i)

def value (k : ℕ) (p : Σ _i : ℕ, ℕ) : ℕ := term k p.1 * term k p.2

theorem grid_card (s : ℕ) : (grid s).card = D s := by
  simp only [grid,D,card_sigma,Nat.card_Icc]

theorem mem_grid : (⟨m,n⟩ : Σ _i : ℕ, ℕ) ∈ grid s ↔ 0 < m ∧ m ≤ n ∧ m*n < s^2 := by
  simp only [grid,mem_sigma,mem_Icc]
  constructor
  · rintro ⟨⟨hm,hs⟩,lo,hi⟩
    rw [Nat.le_div_iff_mul_le hm,mul_comm] at hi
    exact ⟨hm,lo,by have : 0 < s^2 := by nlinarith
                    omega⟩
  · rintro ⟨hm,lo,hi⟩
    rw [Nat.le_div_iff_mul_le hm,mul_comm]
    exact ⟨⟨hm,by nlinarith⟩,lo,by omega⟩

/-- A larger index product in a collision must be at least the apex square. -/
private theorem large_side {t : ℕ} (ht : 2 ≤ t)
    (hm : 0 < m) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (lt : m*n < a*b)
    (eq : m+n+(t^2-1)*(m*n) = a+b+(t^2-1)*(a*b)) :
    (t+1)^2 ≤ a*b := by
  have pulse := Nat.mul_le_mul_left (t^2-1) (show m*n+1 ≤ a*b from lt)
  rw [mul_add,mul_one] at pulse
  have lo : m+n ≤ m*n+1 := by nlinarith
  have tk : t^2 - 1 + 1 = t^2 := Nat.sub_add_cancel (by nlinarith)
  have high : a+b+t^2 ≤ a*b+1 := by omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  have u : t^2 ≤ i*j := by nlinarith
  have v : 2*t ≤ i+j := by
    by_contra! less
    nlinarith [Nat.mul_self_lt_mul_self less, sq_nonneg ((i : ℤ) - j)]
  nlinarith

/-- No two sorted pairs below the last index-product boundary can collide. -/
theorem strict_unique {t : ℕ} (ht : 2 ≤ t)
    (hm : 0 < m) (mn : m ≤ n) (hp : m*n < (t+1)^2)
    (ha : 0 < a) (ab : a ≤ b) (hq : a*b < (t+1)^2)
    (eq : term (t^2-1) m * term (t^2-1) n = term (t^2-1) a * term (t^2-1) b) :
    m=a ∧ n=b := by
  have hk : 0 < t^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  rw [le_antisymm_iff,index_le hk,index_le hk,← le_antisymm_iff] at eq
  have hn := hm.trans_le mn
  have hb := ha.trans_le ab
  rcases lt_trichotomy (m*n) (a*b) with lt|same|gt
  · exact (hq.not_ge (large_side ht hm hn ha hb lt eq)).elim
  · rw [same] at eq
    have add : m+n = a+b := by omega
    have sameFirst : m=a := by
      rcases lt_trichotomy m a with lt|e|gt
      · have l : (m : ℤ) < a := by exact_mod_cast lt
        have r : (m : ℤ) < b := by exact_mod_cast lt.trans_le ab
        nlinarith [congrArg (fun x => m*x) add, mul_pos (sub_pos.mpr l) (sub_pos.mpr r)]
      · exact e
      · have l : (a : ℤ) < m := by exact_mod_cast gt
        have r : (a : ℤ) < n := by exact_mod_cast gt.trans_le mn
        nlinarith [congrArg (fun x => a*x) add, mul_pos (sub_pos.mpr l) (sub_pos.mpr r)]
    exact ⟨sameFirst,by omega⟩
  · exact (hp.not_ge (large_side ht ha hb hm hn gt eq.symm)).elim

private theorem grid_inj {t : ℕ} (ht : 2 ≤ t) (hs : s ≤ t+1) :
    Set.InjOn (value (t^2-1)) ↑(grid s) := by
  rintro ⟨m,n⟩ h ⟨a,b⟩ g eq
  obtain ⟨hm,mn,hp⟩ := mem_grid.mp h
  obtain ⟨ha,ab,hq⟩ := mem_grid.mp g
  have z : s^2 ≤ (t+1)^2 := by nlinarith
  obtain ⟨rfl,rfl⟩ := strict_unique ht hm mn (hp.trans_le z) ha ab (hq.trans_le z) eq
  rfl

theorem products_grid (hk : 0 < k) (hs : 0 < s) (hw : s^2 ≤ k+2*s) :
    products k s = insert (term k s ^ 2) ((grid s).image (value k)) := by
  ext q
  rw [mem_insert,mem_image]
  constructor
  · intro h
    obtain ⟨m,hm,h⟩ := mem_biUnion.mp h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    obtain ⟨hn,bound⟩ := mem_filter.mp hn
    have lo := (mem_Icc.mp hm).1
    have mn := (mem_Icc.mp hn).1
    rcases (apex_window hk hw lo (lo.trans mn)).mp bound with lt|⟨rfl,rfl⟩
    · exact Or.inr ⟨⟨m,n⟩,mem_grid.mpr ⟨lo,mn,lt⟩,rfl⟩
    · exact Or.inl (sq _).symm
  · rintro (rfl|⟨⟨m,n⟩,h,rfl⟩)
    · rw [sq]
      exact sorted_product hk hs le_rfl (le_of_eq (sq _).symm)
    · obtain ⟨hm,mn,hp⟩ := mem_grid.mp h
      exact sorted_product hk hm mn ((apex_window hk hw hm (hm.trans_le mn)).2 (Or.inl hp))

/-- At the first shared height the diagonal value already appears in row one. -/
theorem rank_eq_D {t : ℕ} (ht : 2 ≤ t) : N t = D (t+1) := by
  have hk : 0 < t^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  have e : t^2-1+1 = t^2 := Nat.sub_add_cancel (by nlinarith)
  have u : (t+1)^2 = t^2 + 2*t + 1 := by ring
  have hit : term (t^2-1) (t+1) ^ 2 ∈ (grid (t+1)).image (value (t^2-1)) := by
    refine mem_image.mpr ⟨⟨1,t^2+2*t⟩,mem_grid.mpr ⟨by decide,by omega,by nlinarith⟩,?_⟩
    change term _ 1 * term _ (t^2 + 2*t) = _
    rw [sq (term _ _),le_antisymm_iff,index_le hk,index_le hk,← le_antisymm_iff]
    nlinarith [congrArg (fun a => a*(t^2+2*t)) e]
  rw [rank_as_products _ ht,products_grid hk (by omega) (by omega),
      insert_eq_of_mem hit,card_image_of_injOn (grid_inj ht le_rfl),grid_card]

/-- At the preceding apex the diagonal value is new. -/
theorem prev_eq_D {t : ℕ} (ht : 2 ≤ t) :
    (Levels (t^2-1) (term (t^2-1) t : ℝ)).ncard = D t + 1 := by
  have hk : 0 < t^2-1 := Nat.sub_pos_of_lt (by nlinarith)
  have fresh : term (t^2-1) t ^ 2 ∉ (grid t).image (value (t^2-1)) := by
    intro h
    obtain ⟨⟨m,n⟩,g,hv⟩ := mem_image.mp h
    obtain ⟨hm,mn,hp⟩ := mem_grid.mp g
    rw [sq (term _ _)] at hv
    obtain ⟨rfl,rfl⟩ := strict_unique ht hm mn (by nlinarith)
      (by omega : 0 < t) le_rfl (by nlinarith) hv
    nlinarith
  rw [levels_card hk,products_grid hk (by omega) (by omega),
      card_insert_of_notMem fresh,card_image_of_injOn (grid_inj ht (by omega)),grid_card]

theorem rank_previous_eight : (Levels 8 25).ncard = 12 := by
  rw [show (25:ℝ) = (term 8 3 : ℝ) by norm_num [term],levels_card (by decide : 0 < 8)]
  decide

theorem rank_above_previous_eight : (Levels 8 33 \ Levels 8 25).ncard = 12 := by
  have sub : Levels 8 25 ⊆ Levels 8 33 := by
    rintro h ⟨pos,le,x⟩
    exact ⟨pos,le.trans (by norm_num),x⟩
  have fin : (Levels 8 25).Finite := by
    rw [show (25:ℝ) = (term 8 3 : ℝ) by norm_num [term]]
    exact levels_finite (by decide) _
  rw [Set.ncard_sdiff sub fin,rank_eight,rank_previous_eight]

theorem rank_two : N 2 = 11 := by
  rw [rank_eq_D (by decide)]
  decide

theorem rank_four : N 4 = 44 := by
  rw [rank_eq_D (by decide)]
  decide

theorem rank_five : N 5 = 68 := by
  rw [rank_eq_D (by decide)]
  decide

theorem rank_bound (t : ℕ) (ht : 2 ≤ t) : 2 * N t ≤ (t+2)*(t+1)^2 := by
  rw [rank_as_products _ ht]
  exact size_products (Nat.sub_pos_of_lt (by nlinarith)) t

theorem rank_lt (t : ℕ) (ht : 4 ≤ t) : N t < (t^2-1)*t := by
  by_cases h : 6 ≤ t
  · have e : t^2-1 + 1 = t^2 := Nat.sub_add_cancel (by nlinarith)
    have hz := congrArg (fun a => a*t) e
    have g : 0 ≤ (t-6)*(t^2+2*t+5) := Nat.zero_le _
    have d : t-6+6 = t := Nat.sub_add_cancel h
    have u := congrArg (fun a => a*(t^2+2*t+5)) d
    nlinarith [rank_bound t (by omega)]
  · interval_cases t
    · rw [rank_four]; decide
    · rw [rank_five]; decide

theorem rank_iff {t : ℕ} (ht : 2 ≤ t) : N t = (t^2-1)*t ↔ t = 3 := by
  by_cases h : 4 ≤ t
  · exact iff_of_false (rank_lt t h).ne (by omega)
  · interval_cases t
    · rw [rank_two]; decide
    · rw [rank_eq_D (by decide)]; decide

end TriOctagon.SRGLevelRank
