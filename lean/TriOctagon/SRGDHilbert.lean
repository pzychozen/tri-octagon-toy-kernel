module

public import TriOctagon.SRGDShared
public import TriOctagon.SRGDMoving
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring

/-!
# Finite windows of real inner products for Addendum D

Arithmetic enclosures and the measured input bounds remain hypotheses.
The finite Gram, difference, cross-history and speed deductions below
apply to arbitrary real inner product spaces.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.SRGDHilbert

open TriOctagon.SRGDShared TriOctagon.SRGDMoving

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {t n i j k : ℕ} {X Y : ℕ → E} {m : ℕ → ℝ}

/-- A stationary Gram block on the closed window from t through t+n. -/
def Block (X : ℕ → E) (m : ℕ → ℝ) (t n : ℕ) : Prop :=
  ∀ i j : ℕ, i+j ≤ n → inner ℝ (X (t+i)) (X (t+i+j)) = m j

def Target (m : ℕ → ℝ) : Prop :=
  m 0 = 1 ∧ Enclosed (m 1) (m 2) (m 3) (m 4) (m 5) (m 6)

def diff (X : ℕ → E) : ℕ → ℕ → E
  | 0 => X
  | k+1 => fun t => diff X k (t+1) - diff X k t

def lap (m : ℕ → ℝ) : ℕ → ℝ
  | 0 => 2*m 0 - 2*m 1
  | j+1 => 2*m (j+1) - m j - m (j+2)

def levels (m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => m
  | k+1 => lap (levels m k)

theorem differenced (h : Block X m t (n+1)) :
    Block (fun i => X (i+1)-X i) (lap m) t n := by
  intro i j r
  simp only [inner_sub_left,inner_sub_right]
  cases j with
  | zero =>
    have hi := h i 1 (by omega)
    have hj := h (i+1) 0 (by omega)
    have hk := h i 0 (by omega)
    simp only [Nat.add_zero, ← Nat.add_assoc] at *
    rw [lap,real_inner_comm (X (t+i)) (X (t+i+1)),hi,hj,hk]
    ring
  | succ j =>
    have a := h (i+1) (j+1) (by omega)
    have b := h i (j+2) (by omega)
    have c := h (i+1) j (by omega)
    have d := h i (j+1) (by omega)
    rw [show t+(i+1)+(j+1) = t+i+(j+1)+1 by omega,← Nat.add_assoc] at a
    rw [show t+i+(j+2) = t+i+(j+1)+1 by omega] at b
    rw [show t+(i+1)+j = t+i+(j+1) by omega,← Nat.add_assoc] at c
    rw [a,b,c,d,lap]
    ring

theorem levels_block (h : Block X m t n) (hk : k ≤ n) :
    Block (diff X k) (levels m k) t (n-k) := by
  induction k with
  | zero => simpa only [diff,levels,Nat.sub_zero] using h
  | succ k ih =>
    have p := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at p
    exact differenced p

def bound : ℕ → ℝ
  | 0 => 10000000
  | 1 => 1195078
  | 2 => 221777
  | 3 => 44838
  | 4 => 9310
  | 5 => 1952
  | _ => 411

theorem levels_cap (v : Target m) (hk : k ≤ 6) :
    100000000000000 * levels m k 0 ≤ bound k ^ 2 := by
  obtain ⟨h0,e⟩ := v
  obtain ⟨a,b,c,d,f,g,_⟩ := energy_caps _ _ _ _ _ _ e
  unfold rough at f
  interval_cases k
  · simp only [levels,h0,bound]; norm_num
  · simp only [levels, lap, h0, bound]; linarith only [a]
  · simp only [levels, lap, h0, bound]; linarith only [b]
  · simp only [levels, lap, h0, bound]; linarith only [c]
  · simp only [levels, lap, h0, bound]; linarith only [d]
  · simp only [levels, lap, h0, bound]; linarith only [f]
  · simp only [levels, lap, h0, bound]; linarith only [g]

theorem norm_bound (h : Block X m t n) (v : Target m) (hij : i+k ≤ n) (hk : k ≤ 6) :
    10000000 * ‖diff X k (t+i)‖ ≤ bound k := by
  have a := levels_block h (by omega : k ≤ n) i 0 (by omega)
  rw [Nat.add_zero,real_inner_self_eq_norm_sq] at a
  have q := levels_cap v hk
  rw [← a] at q
  apply le_of_sq_le_sq
  · linarith only [q]
  · interval_cases k <;> norm_num [bound]


/-- Scale cross products by 10^14 to make the subsequent bounds integral. -/
def scaled (X Y : ℕ → E) (i j : ℕ) : ℝ := 100000000000000 * inner ℝ (X i) (Y j)

theorem right_difference (X Y : ℕ → E) (j : ℕ) :
    times dy (scaled X Y) j = scaled X (diff Y j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext a b
    rw [times,ih]
    simp only [scaled,dy,diff,inner_sub_right,mul_sub]

theorem left_difference (X Y : ℕ → E) (i a b : ℕ) :
    times dx (scaled X Y) i a b = scaled (diff X i) Y a (b+i) := by
  induction i generalizing a b with
  | zero => rfl
  | succ i ih =>
    rw [times,dx,ih,ih,show b+1+i=b+(i+1) by omega]
    simp only [scaled,diff,inner_sub_left,mul_sub]

/-- The shift by i on the second trajectory is forced by the difference rule. -/
theorem row_value (X Y : ℕ → E) (i j t : ℕ) :
    row (scaled X Y) i j t =
      100000000000000 * inner ℝ (diff X i t) (diff Y j (t+i)) := by
  rw [row,right_difference,left_difference]
  rfl

theorem row_bound (a : Block X m t 6) (b : Block Y m t 6)
    (v : Target m) (i j : ℕ) (p : i+j ≤ 6) :
    -bound i * bound j ≤ row (scaled X Y) i j t ∧
    row (scaled X Y) i j t ≤ bound i * bound j := by
  have l := norm_bound a v (by omega : 0+i ≤ 6) (by omega)
  have r := norm_bound b v p (by omega)
  rw [Nat.add_zero] at l
  have cap := mul_le_mul l r (by positivity) (le_trans (by positivity) l)
  have c := abs_real_inner_le_norm (diff X i t) (diff Y j (t+i))
  rw [row_value, neg_mul, ← abs_le]
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 100000000000000)]
  linarith only [cap,c]

/-- A pair of seven-reading target windows forces a simultaneous similarity
cap without any constraint on observer speed. -/
theorem synchronous_cap (a : Block X m t 6) (b : Block Y m t 6) (v : Target m) :
    -138364748052 ≤ six (fun i => scaled X Y i i) t ∧
    six (fun i => scaled X Y i i) t ≤ 138364748052 := by
  exact signed_cap _ _
    (row_bound a b v 0 6 (by decide))
    (row_bound a b v 1 5 (by decide))
    (row_bound a b v 2 4 (by decide))
    (row_bound a b v 3 3 (by decide))
    (row_bound a b v 4 2 (by decide))
    (row_bound a b v 5 1 (by decide))
    (row_bound a b v 6 0 (by decide))

theorem synchronous_limit (a : Block X m t 6) (b : Block Y m t 6) (v : Target m)
    (p : ℕ → ℝ) (δ : ℝ)
    (err : ∀ j, j ≤ 6 → |p (t+j) - inner ℝ (X (t+j)) (Y (t+j))| ≤ δ)
    (data : 203073000000 ≤ |six (fun i => 100000000000000*p i) t|) :
    1011066436 < 100000000000000*δ := by
  apply minimum_distortion (fun i => 100000000000000*p i) _
    t (100000000000000*δ) _ (synchronous_cap a b v)
  · rcases le_abs.mp data with h|h <;> [exact Or.inl h; exact Or.inr (by linarith)]
  · intro j hj
    obtain ⟨lo,hi⟩ := abs_le.mp (err j hj)
    unfold scaled
    constructor <;> linarith only [lo,hi]


omit [InnerProductSpace ℝ E] in
theorem difference_sub (X Y : ℕ → E) (k i : ℕ) :
    diff (fun j => X j-Y j) k i = diff X k i - diff Y k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [diff,ih]
    abel

theorem fixed_frame (U : E →ₗᵢ[ℝ] F) (X : ℕ → E) (k i : ℕ) :
    diff (fun j => U (X j)) k i = U (diff X k i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [diff,ih,map_sub]

omit [InnerProductSpace ℝ F] in
/-- The row of fifth-difference absolute coefficients is 1,5,10,10,5,1.
Freezing the observer at index two incurs distances 2,1,0,1,2,3. -/
theorem fifth_triangle (Z : ℕ → F) (t : ℕ) (δ : ℝ)
    (a : ‖Z t‖ ≤ 2*δ) (b : ‖Z (t+1)‖ ≤ δ) (c : ‖Z (t+2)‖ ≤ 0)
    (d : ‖Z (t+3)‖ ≤ δ) (e : ‖Z (t+4)‖ ≤ 2*δ) (f : ‖Z (t+5)‖ ≤ 3*δ) :
    ‖diff Z 5 t‖ ≤ 30*δ := by
  have step (k i : ℕ) :
      ‖diff Z (k+1) (t+i)‖ ≤ ‖diff Z k (t+(i+1))‖ + ‖diff Z k (t+i)‖ :=
    norm_sub_le _ _
  change ‖diff Z 0 (t+0)‖ ≤ 2*δ at a
  change ‖diff Z 0 (t+1)‖ ≤ δ at b
  change ‖diff Z 0 (t+2)‖ ≤ 0 at c
  change ‖diff Z 0 (t+3)‖ ≤ δ at d
  change ‖diff Z 0 (t+4)‖ ≤ 2*δ at e
  change ‖diff Z 0 (t+5)‖ ≤ 3*δ at f
  change ‖diff Z 5 (t+0)‖ ≤ 30*δ
  linarith only [a,b,c,d,e,f,step 0 0,step 0 1,step 0 2,step 0 3,step 0 4,
    step 1 0,step 1 1,step 1 2,step 1 3,
    step 2 0,step 2 1,step 2 2,
    step 3 0,step 3 1,
    step 4 0]

/-- The maps on the finite window need only be close on the unit sphere. -/
def Slow (U : ℕ → E →ₗᵢ[ℝ] F) (δ : ℝ) : Prop :=
  ∀ i, i<14 → ∀ x : E, ‖x‖ = 1 → ‖U (i+1) x - U i x‖ ≤ δ

variable {U : ℕ → E →ₗᵢ[ℝ] F} {δ : ℝ}

theorem drift (s : Slow U δ) (x : E) (h : ‖x‖ = 1) (i j : ℕ) (p : i+j ≤ 14) :
    ‖U (i+j) x - U i x‖ ≤ (j:ℝ)*δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have b := s (i+j) (by omega) x h
    have r := dist_triangle (U (i+j+1) x) (U (i+j) x) (U i x)
    simp only [dist_eq_norm] at r
    rw [←Nat.add_assoc,Nat.cast_add,Nat.cast_one]
    linarith only [b,r,ih (by omega)]

theorem moving_fifth (a : Block (fun i => U i (X i)) m 0 14) (v : Target m)
    (s : Slow U δ) (t : ℕ) (ht : t < 10) :
    ‖diff X 5 t‖ ≤ 1952/10000000 + 30*δ := by
  let Y := fun i => U i (X i)
  let Z := fun i => U (t+2) (X i) - Y i
  have unit (i : ℕ) (hi : i ≤ 14) : ‖X i‖ = 1 := by
    have z := a i 0 (by omega)
    simp only [Nat.zero_add,Nat.add_zero,real_inner_self_eq_norm_sq,
      LinearIsometry.norm_map,v.1] at z
    nlinarith [norm_nonneg (X i)]
  have w : ‖diff Z 5 t‖ ≤ 30*δ := by
    apply fifth_triangle
    · simpa [Z,Y] using drift s _ (unit t (by omega)) t 2 (by omega)
    · simpa [Z,Y, Nat.add_assoc] using s (t+1) (by omega) _ (unit (t+1) (by omega))
    · simp [Z,Y]
    · rw [show Z (t+3) = U (t+2) (X (t+3)) - U (t+3) (X (t+3)) from rfl,norm_sub_rev]
      exact s (t+2) (by omega) _ (unit (t+3) (by omega))
    · unfold Z Y
      rw [norm_sub_rev]
      simpa [Nat.add_assoc] using drift s _ (unit (t+4) (by omega)) (t+2) 2 (by omega)
    · unfold Z Y
      rw [norm_sub_rev]
      simpa [Nat.add_assoc] using drift s _ (unit (t+5) (by omega)) (t+2) 3 (by omega)
  unfold Z at w
  rw [difference_sub,fixed_frame] at w
  have r := (norm_sub_norm_le _ _).trans w
  rw [LinearIsometry.norm_map] at r
  have g := norm_bound a v (by omega : t+5≤14) (by decide)
  change 10000000 * ‖diff Y 5 (0+t)‖ ≤ 1952 at g
  rw [Nat.zero_add] at g
  linarith only [r,g]

def cost (X : ℕ → E) : ℝ := ∑ i ∈ Finset.range 10, ‖diff X 5 i‖^2

theorem moving_speed (a : Block (fun i => U i (X i)) m 0 14) (v : Target m)
    (s : Slow U δ) (pos : 0 ≤ δ) (certificate : 15 ≤ 2097152 * cost X) :
    2168 < 100000000*δ := by
  have c : cost X ≤ ∑ _i ∈ Finset.range 10, (1952/10000000 + 30*δ)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact pow_le_pow_left₀ (norm_nonneg _) (moving_fifth a v s i (Finset.mem_range.mp hi)) 2
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at c
  apply speed_limit _ (1952/10000000) (30*δ) _ certificate
  · norm_num at c
    linarith only [c]
  · norm_num
  · norm_num
  · positivity
  · exact le_rfl

end TriOctagon.SRGDHilbert
