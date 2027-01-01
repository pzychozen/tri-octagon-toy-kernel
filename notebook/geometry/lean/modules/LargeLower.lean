import LargeDecay

/-! Each dyadic block below the square-root cutoff contributes at least k/8
different levels. The argument uses positive indices and counts each unordered
pair once. -/
noncomputable section
namespace TriOctagon.LargeLower
open SRGHilbert SRGShared SRGClosest SRGLevelRank LargeSpan LargeDecay Finset

variable {k s j x y a b : ℕ} {h : ℝ}

def cells (k s : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range s).sigma fun i => Icc (i+1) (k/(i+1))

theorem cell {p : Σ _ : ℕ, ℕ} (hp : p ∈ cells k s) :
    p.1+1 ≤ p.2 ∧ (p.1+1)*p.2 ≤ k := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_sigma.mp hp).2
  exact ⟨lo,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hi⟩

theorem unique (hk : 0 < k) (hx : 0 < x) (hy : x ≤ y) (xy : x*y ≤ k)
    (ha : 0 < a) (hb : a ≤ b) (ab : a*b ≤ k)
    (he : term k x*term k y = term k a*term k b) : x = a ∧ y = b := by
  have hi : x+y ≤ k+1 := by nlinarith
  have hj : a+b ≤ k+1 := by nlinarith
  have e : x+y+k*(x*y) = a+b+k*(a*b) := by
    apply Nat.eq_of_mul_eq_mul_left hk
    unfold term at he
    nlinarith only [he]
  have same : x*y = a*b := by
    rcases lt_trichotomy (x*y) (a*b) with h|h|h
    · have g := Nat.mul_le_mul_left k (show x*y+1 ≤ a*b by omega)
      rw [mul_add,mul_one] at g
      omega
    · exact h
    · have g := Nat.mul_le_mul_left k (show a*b+1 ≤ x*y by omega)
      rw [mul_add,mul_one] at g
      omega
  rw [same] at e
  have := pair_unique (Nat.add_right_cancel e) same
  omega

theorem cell_inj (hk : 0 < k) (s : ℕ) :
    Set.InjOn (read k) (↑(cells k s) : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨i,n⟩ hi ⟨j,m⟩ hj eq
  have h₁ := cell (k:=k) (s:=s) (p:=⟨i,n⟩) hi
  have h₂ := cell (k:=k) (s:=s) (p:=⟨j,m⟩) hj
  have hp : term k (i+1)*term k n = term k (j+1)*term k m :=
    Nat.cast_injective ((Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp eq)
  obtain ⟨a,b⟩ := unique hk (Nat.succ_pos i) h₁.1 h₁.2 (Nat.succ_pos j) h₂.1 h₂.2 hp
  change n = m at b
  rw [Nat.succ.inj a,b]

theorem include_cells (hk : 35 ≤ k) (sh : Shared k h) (s : ℕ) :
    read k '' (↑(cells k s) : Set (Σ _ : ℕ, ℕ)) ⊆ Levels k h := by
  rintro _ ⟨⟨i,n⟩,hi,rfl⟩
  have a := cell (k:=k) (s:=s) (p:=⟨i,n⟩) hi
  change i+1 ≤ n ∧ (i+1)*n ≤ k at a
  have ht (m : ℕ) (hm : 0 < m) : Nonunit k (term k m) :=
    ⟨by unfold term; have := Nat.mul_pos (show 0 < k by omega) hm; omega,m,rfl⟩
  have b := ht (i+1) (by omega)
  have c := ht n (by omega)
  have ab := Nat.mul_pos (lt_trans Nat.zero_lt_one b.1) (lt_trans Nat.zero_lt_one c.1)
  refine ⟨Real.sqrt_pos.mpr (by exact_mod_cast ab),?_,(_, _),b,c,rfl⟩
  refine le_trans ?_ (row_le hk sh (le_refl (k+1)))
  apply Real.sqrt_le_sqrt
  apply Nat.cast_le.mpr
  change term k (i+1)*term k n ≤ (k+1)*term k (k+1)
  have sm : i+1+n ≤ k+1 := by nlinarith [a.1,a.2]
  unfold term
  nlinarith only [Nat.mul_le_mul_left k sm,Nat.mul_le_mul_left (k*k) a.2]

theorem lower_count (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) (s : ℕ) :
    (cells k s).card ≤ (Levels k h).ncard := by
  have fin := Set.Finite.subset
    (((pairs _ _).finite_toSet).image _) (covered (by omega : 0 < k) (upper hk first))
  have bound := Set.ncard_le_ncard (include_cells hk first.1 s) fin
  rwa [(cell_inj (k:=k) (by omega) s).ncard_image,Set.ncard_coe_finset] at bound

theorem contribution (x s k : ℕ) (hx : 0 < x) (hs : x ≤ 2*s)
    (cap : 2*(2*s)^2 ≤ k) : k ≤ 8*s*(Icc x (k/x)).card := by
  have hq : 2*x ≤ k/x := by
    apply (Nat.le_div_iff_mul_le hx).mpr
    nlinarith [Nat.mul_le_mul hs hs]
  have card : k/x+1 ≤ 2*(Icc x (k/x)).card := by
    rw [Nat.card_Icc]
    omega
  have hdiv : k < (k/x+1)*x :=
    (Nat.div_lt_iff_lt_mul hx).mp (by omega)
  exact hdiv.le.trans ((Nat.mul_le_mul card hs).trans (by nlinarith))

theorem block (hs : 0 < s) (cap : 2*(2*s)^2 ≤ k) :
    k + 8*(cells k s).card ≤ 8*(cells k (2*s)).card := by
  have aux : s*k ≤ 8*s*∑ i ∈ range s, (Icc (s+i+1) (k/(s+i+1))).card := by
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ range s, k := by simp
      _ ≤ _ := sum_le_sum fun i hi =>
        contribution _ _ _ (by omega) (by have := mem_range.mp hi; omega) cap
  have cost : k ≤ 8 * ∑ i ∈ range s, (Icc (s+i+1) (k/(s+i+1))).card := by
    apply Nat.le_of_mul_le_mul_left _ hs
    rw [← mul_assoc, mul_comm s 8]
    exact aux
  unfold cells
  rw [card_sigma,card_sigma,two_mul,sum_range_add]
  omega

theorem blocks (cap : 2*(2^j)^2 ≤ k) : j*k ≤ 8*(cells k (2^j)).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' 2 j] at cap
    rw [pow_succ',Nat.succ_mul]
    have hg : 2*(2^j)^2 ≤ k := by nlinarith
    exact (Nat.add_comm _ _).trans_le ((Nat.add_le_add_left (ih hg) _).trans
      (block (by positivity) cap))

theorem lower_log (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h)
    (cap : 2^(2*j+1) ≤ k) : j*k ≤ 8*(Levels k h).ncard := by
  rw [pow_succ',mul_comm 2 j,pow_mul] at cap
  exact (blocks cap).trans (Nat.mul_le_mul_left _ (lower_count hk first _))

theorem lower_by_step (hk : 35 ≤ k) (first : IsLeast {z : ℝ | Shared k z} h) :
    ((Nat.log 2 k - 1)/2)*k ≤ 8*(Levels k h).ncard := by
  apply lower_log hk first
  have hp : 1 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simp;omega)
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*((Nat.log 2 k-1)/2)+1 ≤ Nat.log 2 k)).trans
    (Nat.pow_log_le_self 2 (by omega))

end TriOctagon.LargeLower
