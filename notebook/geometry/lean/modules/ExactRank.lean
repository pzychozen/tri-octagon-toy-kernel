import TriOctagon.SRGClosest
import TriOctagon.SRGLevelRank
import Mathlib.Data.Nat.Sqrt

/-! An exact floor sum for the distinct rank of a first shared height.
Sorting removes reflection. Deleting the outer pair at the last level
removes exactly one more entry, including in the balanced case. -/
noncomputable section
namespace TriOctagon.ExactRank
open SRGHilbert SRGShared SRGClosest SRGLevelRank Finset

abbrev Cell := Σ _ : ℕ, ℕ
def cells (k Q : ℕ) : Finset Cell :=
  (Icc 1 ((Nat.sqrt Q - 1)/k)).sigma fun m => Icc m ((Q / L k m - 1)/k)
def height (k : ℕ) (p : Cell) := Real.sqrt ((L k p.1 * L k p.2 : ℕ) : ℝ)
def outer (k u v : ℕ) : Cell := ⟨1,1+u+v+k⟩
def diam (k : ℕ) (p : Cell) := L k p.1 + L k p.2

variable {k u v m n Q : ℕ} {p q : Cell}

theorem row_condition (hk : 0 < k) (hn : 0 < n) :
    n ≤ (Q / L k m - 1)/k ↔ L k m * L k n ≤ Q := by
  have a : 0 < L k m := by unfold L; omega
  rw [Nat.le_div_iff_mul_le hk,mul_comm (L k m),← Nat.le_div_iff_mul_le a]
  have b := Nat.mul_pos hk hn
  simp only [L,mul_comm n k]
  omega

theorem in_cells (hk : 0 < k) :
    p ∈ cells k Q ↔ 0 < p.1 ∧ p.1 ≤ p.2 ∧ L k p.1 * L k p.2 ≤ Q := by
  simp only [cells,mem_sigma,mem_Icc]
  constructor
  · rintro ⟨⟨a,_⟩,b,c⟩
    exact ⟨a,b,(row_condition hk (a.trans b)).mp c⟩
  · rintro ⟨a,b,c⟩
    refine ⟨⟨a,?_⟩,b,(row_condition hk (a.trans_le b)).mpr c⟩
    have d : L k p.1 ≤ Nat.sqrt Q := by
      apply Nat.le_sqrt.mpr
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left k b) 1)).trans c
    rw [Nat.le_div_iff_mul_le hk,mul_comm]
    unfold L at d
    omega

theorem count (k Q : ℕ) :
    (cells k Q).card =
      ∑ m ∈ Icc 1 ((Nat.sqrt Q - 1)/k), ((Q / L k m - 1)/k + 1 - m) := by
  simp only [cells,card_sigma,Nat.card_Icc]

theorem represents (hk : 0 < k) (hp : p ∈ cells k Q) :
    (L k p.1,L k p.2) ∈ fiber k (height k p) := by
  obtain ⟨a,b,_⟩ := (in_cells hk).mp hp
  have h (i : ℕ) (hi : 0 < i) : Nonunit k (L k i) :=
    ⟨by unfold L; have := Nat.mul_pos hk hi; omega,i,rfl⟩
  exact ⟨h _ a,h _ (a.trans_le b),rfl⟩

theorem image_full (hk : 0 < k) (Q : ℕ) :
    Levels k (Real.sqrt (Q:ℝ)) = height k '' (↑(cells k Q) : Set Cell) := by
  ext t
  constructor
  · rintro ⟨_,le,⟨a,b⟩,⟨ha,m,ea⟩,⟨hb,n,eb⟩,eq⟩
    change Real.sqrt ((a*b : ℕ):ℝ) = t at eq
    change a = L k m at ea
    change b = L k n at eb
    subst a b
    have hm : 0 < m := by by_contra! h; rw [show m = 0 by omega] at ha; simp [L] at ha
    have hn : 0 < n := by by_contra! h; rw [show n = 0 by omega] at hb; simp [L] at hb
    have bound : L k m * L k n ≤ Q := by
      have e := (Real.sqrt_le_sqrt_iff (Nat.cast_nonneg Q)).mp (eq.le.trans le)
      exact_mod_cast e
    rcases Nat.le_total m n with h|h
    · exact ⟨⟨m,n⟩,(in_cells hk).mpr ⟨hm,h,bound⟩,eq⟩
    · rw [mul_comm (L k m)] at bound eq
      exact ⟨⟨n,m⟩,(in_cells hk).mpr ⟨hn,h,bound⟩,eq⟩
  · rintro ⟨p,hp,rfl⟩
    have hf := represents hk hp
    exact ⟨(fiber_product hf).1,Real.sqrt_le_sqrt (Nat.cast_le.mpr ((in_cells hk).mp hp).2.2),
      _,hf⟩

theorem out (hk : 1 < k) (hc : Closest k u v) :
    outer k u v ∈ cells k (firstSq k u v) ∧
    height k (outer k u v) = Real.sqrt (firstSq k u v : ℝ) :=
  ⟨(in_cells (by omega)).mpr ⟨Nat.zero_lt_one,by simp [outer];omega,(outer_formula hc.1).le⟩,
    by simp [height,outer,outer_formula hc.1]⟩

theorem erased_image (hk : 1 < k) (hc : Closest k u v) :
    Levels k (Real.sqrt (firstSq k u v:ℝ)) =
      height k '' (↑((cells k (firstSq k u v)).erase (outer k u v)) : Set Cell) := by
  have kp : 0 < k := by omega
  have hu := Nat.pos_of_mul_pos_right (show 0 < u*v by rw [hc.1]; omega)
  have hv := Nat.pos_of_mul_pos_left (show 0 < u*v by rw [hc.1]; omega)
  have inside : L k (1+u)*L k (1+v) = firstSq k u v := by
    have m : u*v = L k 1 * 1 := by simp [L,hc.1,add_comm]
    rw [realize_normal_form m,mul_one,outer_formula hc.1]
  rw [image_full kp]
  ext t
  constructor
  · rintro ⟨p,hp,rfl⟩
    by_cases e : p = outer k u v
    · rw [e,(out hk hc).2]
      rcases Nat.le_total u v with ord|ord
      · refine ⟨⟨1+u,1+v⟩,mem_erase.mpr ⟨?_,(in_cells kp).mpr
          ⟨by simp,by simp [ord],inside.le⟩⟩,by simp [height,inside]⟩
        intro bad
        have h : 1+u = 1 := congrArg Sigma.fst bad
        omega
      · rw [mul_comm] at inside
        refine ⟨⟨1+v,1+u⟩,mem_erase.mpr ⟨?_,(in_cells kp).mpr
          ⟨by simp,by simp [ord],inside.le⟩⟩,by simp [height,inside]⟩
        intro bad
        have h : 1+v = 1 := congrArg Sigma.fst bad
        omega
    · exact ⟨p,mem_erase.mpr ⟨e,hp⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,(mem_erase.mp hp).2,rfl⟩

theorem order_iff (hk : 0 < k) : L k m ≤ L k n ↔ m ≤ n := by
  unfold L
  rw [Nat.add_le_add_iff_left,mul_le_mul_iff_right₀ hk]

theorem cells_eq (hk : 0 < k) (hp : p ∈ cells k Q) (hq : q ∈ cells k Q)
    (e : height k p = height k q) (d : diam k p = diam k q) : p = q := by
  have f := represents hk hp
  rw [e] at f
  have x := pair_unique d (same_product f (represents hk hq))
  have a := (order_iff hk).mpr ((in_cells hk).mp hp).2.1
  have b := (order_iff hk).mpr ((in_cells hk).mp hq).2.1
  have inj : Function.Injective (L k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel h)
  have e₁ : p.1 = q.1 := inj (by omega)
  have e₂ : p.2 = q.2 := inj (by omega)
  cases p; cases q
  simp only at e₁ e₂
  rw [e₁,e₂]

theorem at_top (hk : 1 < k) (hc : Closest k u v)
    (hp : p ∈ (cells k (firstSq k u v)).erase (outer k u v))
    (e : height k p = Real.sqrt (firstSq k u v:ℝ)) :
    diam k p = 2*(k+1)+k*(u+v) := by
  have kp : 0 < k := by omega
  obtain ⟨ne,mem⟩ := mem_erase.mp hp
  have f := represents kp mem
  rw [e] at f
  have d : diam k p ∈ (fun r : ℕ × ℕ => r.1+r.2) '' fiber k (Real.sqrt (firstSq k u v:ℝ)) :=
    ⟨_,f,rfl⟩
  rw [first_diameters hk hc,Set.mem_insert_iff,Set.mem_singleton_iff] at d
  rcases d with d|d
  · exfalso
    apply ne
    exact cells_eq kp mem (out hk hc).1 (e.trans (out hk hc).2.symm) (by
      rw [d]; simp only [diam,outer,L]; ring)
  · exact d

theorem erased_inj (hk : 1 < k) (hc : Closest k u v) :
    Set.InjOn (height k) (↑((cells k (firstSq k u v)).erase (outer k u v)) : Set Cell) := by
  intro p hp q hq eq
  have kp : 0 < k := by omega
  have a := (mem_erase.mp hp).2
  have b := (mem_erase.mp hq).2
  apply cells_eq kp a b eq
  by_contra ne
  have f := represents kp a
  have g := represents kp b
  rw [← eq] at g
  have sh : Shared k (height k p) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨_,_,_,_,f,g,lt⟩
    · exact ⟨_,_,_,_,g,f,gt⟩
  have endpt : height k p = Real.sqrt (firstSq k u v : ℝ) :=
    le_antisymm (Real.sqrt_le_sqrt (Nat.cast_le.mpr ((in_cells kp).mp a).2.2))
      ((first_least hk hc).2 sh)
  exact ne ((at_top hk hc hp endpt).trans (at_top hk hc hq (eq.symm.trans endpt)).symm)

/-- The ordered-by-size grid counts one extra copy of the first shared level. -/
theorem one_duplicate (hk : 1 < k) (hc : Closest k u v) :
    (Levels k (Real.sqrt (firstSq k u v : ℝ))).ncard + 1 =
      (cells k (firstSq k u v)).card := by
  rw [erased_image hk hc,(erased_inj hk hc).ncard_image,Set.ncard_coe_finset]
  exact card_erase_add_one (out hk hc).1

theorem exact_rank (hk : 1 < k) (hc : Closest k u v) :
    let Q := firstSq k u v
    (Levels k (Real.sqrt (Q:ℝ))).ncard + 1 =
      ∑ m ∈ Icc 1 ((Nat.sqrt Q - 1)/k), ((Q / (1 + k*m) - 1)/k + 1 - m) :=
  (one_duplicate hk hc).trans (count k _)

theorem at_first {h : ℝ} (hk : 1 < k) (hc : Closest k u v)
    (first : IsLeast {z : ℝ | Shared k z} h) :
    let Q := firstSq k u v
    (Levels k h).ncard + 1 =
      ∑ m ∈ Icc 1 ((Nat.sqrt Q - 1)/k), ((Q / (1 + k*m) - 1)/k + 1 - m) := by
  rw [first.unique (first_least hk hc)]
  exact exact_rank hk hc

end TriOctagon.ExactRank
