import TriOctagon.SRGFixedSummits
import TriOctagon.SRGTwoBands


/-! An integral span forces a square product. Testing all factorizations
of k+1 in the small range leaves just six eligible steps. -/
noncomputable section
namespace TriOctagon.SmallSpan
open SRGLevelRank SRGShared SRGClosest SRGFixedSummits SRGHilbert Finset

theorem bottom {k : ℕ} (hk : 1 < k) :
    IsLeast {h : ℝ | (fiber k h).Nonempty} ((k:ℝ) + 1) := by
  constructor
  · refine ⟨(k+1,k+1),?_⟩
    rw [← Nat.cast_add_one,fiber_nat]
    have p : Nonunit k (k+1) := ⟨by omega,1,by ring⟩
    exact ⟨p,p,by ring⟩
  · rintro h ⟨⟨a,b⟩,ha⟩
    exact (fiber_interval ha).1

def candidate (k : ℕ) := k = 3 ∨ k = 4 ∨ k = 8 ∨ k = 12 ∨ k = 15 ∨ k = 24
instance (k : ℕ) : Decidable (candidate k) := by unfold candidate; infer_instance

/-- Integer witnesses for the nonsquare cases, checked below. -/
def witness : ℕ → ℕ → ℕ
  | 2, 1 => 6
  | 2, 3 => 6
  | 5, 1 => 19
  | 5, 2 => 18
  | 5, 3 => 18
  | 6, 1 => 25
  | 7, 1 => 30
  | 7, 2 => 28
  | 7, 4 => 28
  | 9, 1 => 43
  | 9, 2 => 39
  | 9, 5 => 39
  | 10, 1 => 50
  | 11, 1 => 57
  | 11, 2 => 51
  | 11, 3 => 50
  | 11, 4 => 50
  | 13, 1 => 72
  | 13, 2 => 64
  | 14, 1 => 80
  | 14, 3 => 69
  | 14, 5 => 69
  | 16, 1 => 97
  | 17, 1 => 106
  | 17, 2 => 94
  | 17, 3 => 90
  | 18, 1 => 115
  | 19, 1 => 124
  | 19, 2 => 110
  | 19, 4 => 105
  | 19, 5 => 105
  | 20, 1 => 134
  | 20, 3 => 114
  | 21, 1 => 144
  | 21, 2 => 127
  | 22, 1 => 154
  | 23, 1 => 164
  | 23, 2 => 144
  | 23, 3 => 139
  | 23, 4 => 137
  | 25, 1 => 185
  | 25, 2 => 163
  | 26, 1 => 196
  | 26, 3 => 165
  | 27, 1 => 207
  | 27, 2 => 182
  | 27, 4 => 171
  | 28, 1 => 218
  | 29, 1 => 230
  | 29, 2 => 202
  | 29, 3 => 193
  | 29, 5 => 188
  | 30, 1 => 242
  | 31, 1 => 253
  | 31, 2 => 222
  | 31, 4 => 208
  | 32, 1 => 266
  | 32, 3 => 222
  | 33, 1 => 278
  | 33, 2 => 243
  | 34, 1 => 290
  | 34, 5 => 236
  | _, _ => 0

set_option maxHeartbeats 2000000 in
theorem table : ∀ k : Fin 35, ∀ u : Fin 6, 1 < k.val →
    let v := (k.val+1)/u.val
    u.val*v = k.val+1 →
    candidate k.val ∨
    (witness k.val u.val)^2 < firstSq k.val u.val v ∧
    firstSq k.val u.val v < (witness k.val u.val + 1)^2 := by
  decide

theorem small_square {u v k n : ℕ} (hk : 1 < k) (low : k < 35)
    (p : u*v = k+1) (sq : firstSq k u v = n^2) : candidate k := by
  wlog le : u ≤ v generalizing u v
  · exact this (u := v) (v := u) (by rwa [mul_comm]) (by rw [firstSq,mul_comm (k+v)]; exact sq) (by omega)
  have hu : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  have ub : u < 6 := by nlinarith
  have t := table ⟨k,low⟩ ⟨u,ub⟩ hk
  dsimp only at t
  have q : (k+1)/u = v := by rw [← p,Nat.mul_div_cancel_left _ hu]
  rw [q] at t
  rcases t p with h|⟨lo,hi⟩
  · exact h
  · rw [sq] at lo hi
    rcases le_or_gt n (witness k u) with hn|hn
    · exact False.elim (lo.not_ge (Nat.pow_le_pow_left hn 2))
    · exact False.elim (hi.not_ge (Nat.pow_le_pow_left hn 2))

/-- The finite filter proof used in SRGFixedSummits, made available here
for the remaining non-apex cutoff 65. -/
theorem rank_filter {k s : ℕ} {q : ℕ} (hk : 0 < k) (le : q ≤ term k s ^ 2) :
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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem twelve : IsLeast {h : ℝ | Shared 12 h} 65 ∧ (Levels 12 65).ncard = 51 := by
  have e : Real.sqrt (↑((12+1)^2 * (2*12+1) : ℕ)) = 65 := by
    norm_num
    rw [show (4225:ℝ) = 65^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 65)]
  refine ⟨e ▸ prime_first (by decide : 1 < 12) (by decide),?_⟩
  rw [← e,rank_filter (by decide : 0 < 12) (s := 6) (by decide)]
  decide

theorem small {k : ℕ} {h : ℝ} (hk : 1 < k) (low : k < 35)
    (first : IsLeast {z : ℝ | Shared k z} h)
    (e : h = (k:ℝ)+1+((Levels k h).ncard:ℝ)) : k = 8 := by
  obtain ⟨u,v,hc⟩ := exists_closest k
  let n := k+1+(Levels k h).ncard
  have hn : h = ↑n := by simpa only [n,Nat.cast_add,Nat.cast_one] using e
  have sq : firstSq k u v = n^2 := by
    have a := Real.sq_sqrt (Nat.cast_nonneg (firstSq k u v) (α := ℝ))
    rw [← first.unique (first_least hk hc),hn] at a
    exact_mod_cast a.symm
  rcases small_square hk low hc.1 sq with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [first.unique (square_least hk (by decide : 3+1 = 2^2))] at e
    have h3 : (Levels 3 10).ncard = 11 := by exact rank_two
    norm_num [h3] at e
  · rw [small_first_rank hk (by decide) first,first.unique (prime_first hk (by decide))] at e
    norm_num at e
    rw [show (225:ℝ) = 15^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 15)] at e
    norm_num at e
  · rfl
  · rw [first.unique twelve.1,twelve.2] at e
    norm_num at e
  · rw [first.unique (square_least hk (by decide : 15+1 = 4^2))] at e
    have h4 : (Levels 15 76).ncard = 44 := by exact rank_four
    norm_num [h4] at e
  · rw [first.unique (square_least hk (by decide : 24+1 = 5^2))] at e
    have h5 : (Levels 24 145).ncard = 68 := by exact rank_five
    norm_num [h5] at e

end TriOctagon.SmallSpan
