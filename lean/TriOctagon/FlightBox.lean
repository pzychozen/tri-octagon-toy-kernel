module

public import TriOctagon.EntranceReadout

/-! Directed interval operations at the precision needed to propagate
the Fourier input. Same rounding rules as Boxes with a wider binary scale.
The fast square root is used only after both inequalities have been tested. -/
@[expose] public section
namespace TriOctagon.Flight
def S : ℤ := 2^1408
theorem pos : 0 < S := by decide +kernel
theorem positive : (0:ℝ) < S := by exact_mod_cast pos

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def In (a : Box) (x : ℝ) := (a.lo:ℝ) ≤ x*S ∧ x*S ≤ (a.hi:ℝ)
def int (n : ℤ) : Box := ⟨n*S,n*S⟩
def plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
def minus (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
def over (a : Box) (n : ℤ) : Box := ⟨a.lo/n,a.hi/n+1⟩
def lower (a b : Box) :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def upper (a b : Box) :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
def times (a b : Box) : Box := over ⟨lower a b,upper a b⟩ S

variable {a b : Box} {x y : ℝ}

theorem exactInt (n : ℤ) : In (int n) n := by simp [In,int]
theorem In.add (hx : In a x) (hy : In b y) : In (plus a b) (x+y) := by
  simp only [In,plus,add_mul,Int.cast_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem In.sub (hx : In a x) (hy : In b y) : In (minus a b) (x-y) := by
  simp only [In,minus,sub_mul,Int.cast_sub]
  exact ⟨sub_le_sub hx.1 hy.2,sub_le_sub hx.2 hy.1⟩

theorem rounded {n : ℤ} (hn : 0 < n) {v : ℝ}
    (hl : (a.lo:ℝ) ≤ v*n) (hh : v*n ≤ (a.hi:ℝ)) :
    ((over a n).lo:ℝ) ≤ v ∧ v ≤ ((over a n).hi:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    refine le_trans ?_ hl
    change ((a.lo/n:ℤ):ℝ)*n ≤ a.lo
    exact_mod_cast Int.ediv_mul_le a.lo hn.ne'
  · apply (mul_le_mul_iff_left₀ hp).mp
    refine le_trans hh ?_
    change (a.hi:ℝ) ≤ ((a.hi/n+1:ℤ):ℝ)*n
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a.hi hn).le

theorem In.div (hx : In a x) {n : ℤ} (hn : 0 < n) : In (over a n) (x/n) := by
  apply rounded hn
  have h : (0:ℝ) < n := by exact_mod_cast hn
  all_goals rw [show x/n*S*n = x*S by field_simp]
  · exact hx.1
  · exact hx.2

private theorem corners {l r p q u v : ℝ} (hu : l ≤ u ∧ u ≤ r) (hv : p ≤ v ∧ v ≤ q) :
    min (min (l*p) (l*q)) (min (r*p) (r*q)) ≤ u*v ∧
    u*v ≤ max (max (l*p) (l*q)) (max (r*p) (r*q)) := by
  have aux (x : ℝ) : min (x*p) (x*q) ≤ x*v ∧ x*v ≤ max (x*p) (x*q) := by
    rcases le_total 0 x with h|h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv.1 h),
        (mul_le_mul_of_nonneg_left hv.2 h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv.2 h),
        (mul_le_mul_of_nonpos_left hv.1 h).trans (le_max_left _ _)⟩
  rcases le_total 0 v with h|h
  · exact ⟨((min_le_left _ _).trans (aux l).1).trans (mul_le_mul_of_nonneg_right hu.1 h),
      (mul_le_mul_of_nonneg_right hu.2 h).trans ((aux r).2.trans (le_max_right _ _))⟩
  · exact ⟨((min_le_right _ _).trans (aux r).1).trans (mul_le_mul_of_nonpos_right hu.2 h),
      (mul_le_mul_of_nonpos_right hu.1 h).trans ((aux l).2.trans (le_max_left _ _))⟩

theorem In.mul (hx : In a x) (hy : In b y) : In (times a b) (x*y) := by
  have h := corners hx hy
  unfold In times
  apply rounded pos
  all_goals
    rw [show x*y*S*S = x*S*(y*S) by ring]
    simp only [lower,upper,Int.cast_min,Int.cast_max,Int.cast_mul]
  · exact h.1
  · exact h.2

def sq (x : Box) := times x x
def cube (x : Box) := times (sq x) x

theorem In.pow2 (hx : In a x) : In (sq a) (x^2) := by
  rw [pow_two]; exact hx.mul hx
theorem In.pow3 (hx : In a x) : In (cube a) (x^3) := by
  rw [pow_succ]; exact hx.pow2.mul hx


def newton (n : ℕ) : ℕ → ℕ
  | 0 => 16*2^1408
  | i+1 => let t := newton n i; (t+n/t)/2

def fast (n : ℕ) : ℕ :=
  let r := newton n 26
  if r^2 ≤ n ∧ n < (r+1)^2 then r else Nat.sqrt n

theorem fast_eq (n : ℕ) : fast n = Nat.sqrt n := by
  unfold fast
  dsimp only
  split
  · exact ((Nat.eq_sqrt').mpr (by assumption))
  · rfl

def lowerRoot (n : ℤ) := (fast ((n*S).toNat) : ℤ)
def root (u : Box) : Box := ⟨lowerRoot u.lo, lowerRoot u.hi + 1⟩
def invert (u : Box) : Box := ⟨S^2/u.hi,S^2/u.lo+1⟩
def neg (u : Box) := minus (int 0) u

variable {u : Box}
theorem sqrtBracket {n : ℤ} (hn : 0 ≤ n) :
    lowerRoot n ^ 2 ≤ n*S ∧ n*S < (lowerRoot n+1)^2 := by
  have hh := Int.toNat_of_nonneg (mul_nonneg hn pos.le)
  obtain ⟨h₁,h₂⟩ := (Nat.eq_sqrt' (n := (n*S).toNat)).mp rfl
  exact ⟨le_trans (by unfold lowerRoot; rw [fast_eq]; exact_mod_cast h₁ : lowerRoot n ^ 2 ≤ ((n*S).toNat:ℤ)) hh.le,
    lt_of_le_of_lt hh.ge (by unfold lowerRoot; rw [fast_eq]; exact_mod_cast h₂ :
      ((n*S).toNat:ℤ) < (lowerRoot n + 1)^2)⟩

theorem radical (hx : In u x) (hl : 0 ≤ u.lo) : In (root u) (Real.sqrt x) := by
  have he : (0:ℝ) ≤ u.lo := by exact_mod_cast hl
  have hn := he.trans hx.1
  have hu : 0 ≤ u.hi := by exact_mod_cast hn.trans hx.2
  have hp := nonneg_of_mul_nonneg_left hn positive
  have ha : (Real.sqrt x*S)^2 = x*S*S := by rw [mul_pow,Real.sq_sqrt hp];ring
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) positive.le)
    rw [ha]
    exact le_trans (by unfold root; exact_mod_cast (sqrtBracket hl).1 :
      ((root u).lo:ℝ)^2 ≤ u.lo*(S:ℝ)) (mul_le_mul_of_nonneg_right hx.1 positive.le)
  · have : (0:ℤ) ≤ (root u).hi := by unfold root lowerRoot; dsimp; positivity
    apply le_of_sq_le_sq _ (by exact_mod_cast this)
    rw [ha]
    refine le_trans (mul_le_mul_of_nonneg_right hx.2 positive.le) ?_
    unfold root
    exact_mod_cast (sqrtBracket hu).2.le

theorem reciprocal (hx : In u x) (hl : 0 < u.lo) : In (invert u) x⁻¹ := by
  have hn := (show (0:ℝ) < u.lo by exact_mod_cast hl).trans_le hx.1
  have hh : 0 < u.hi := by exact_mod_cast hn.trans_le hx.2
  have hp := pos_of_mul_pos_left hn positive.le
  have eq : x⁻¹*S*(x*S) = (S:ℝ)^2 := by field_simp
  have h0 : (0:ℤ) ≤ (invert u).lo := Int.ediv_nonneg (sq_nonneg _) hh.le
  have h1 : (0:ℤ) ≤ (invert u).hi := add_nonneg (Int.ediv_nonneg (sq_nonneg _) hl.le) (by decide)
  constructor
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans (mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast h0 : (0:ℝ) ≤ (invert u).lo)) ?_
    simp only [invert]
    exact_mod_cast Int.ediv_mul_le (S^(2:ℕ)) hh.ne'
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast h1 : (0:ℝ) ≤ (invert u).hi))
    simp only [invert]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (S^(2:ℕ)) hl).le


end TriOctagon.Flight
