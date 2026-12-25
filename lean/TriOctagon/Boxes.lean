module

public import TriOctagon.SmallRotor

/-! Integer interval arithmetic. Only the endpoint functions are evaluated
on closed data. All enclosure lemmas are over arbitrary real inputs. -/
@[expose] public section
namespace TriOctagon.Boxes

def S : ℤ := 10^30
theorem pos : 0 < S := by decide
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

def err (z : Box) := plus z ⟨-(10^8),10^8⟩
theorem widen (hx : In a x) (hy : |y-x| ≤ 1/10^22) : In (err a) y := by
  have hd : In ⟨-(10^8),10^8⟩ (y-x) := by
    simp only [In,S]
    norm_num
    obtain ⟨h₁,h₂⟩ := abs_le.mp hy
    constructor <;> linarith
  simpa [err] using hx.add hd

def sinBox (z : Box) := err (minus (plus (minus z (over (cube z) 6))
  (over (times (cube z) (sq z)) 120)) (over (times (cube z) (sq (sq z))) 5040))
def cosBox (z : Box) := err (minus (plus (minus (int 1) (over (sq z) 2))
  (over (sq (sq z)) 24)) (over (sq (cube z)) 720))

theorem In.sin (hx : In a x) (hs : |x| ≤ 1/150) : In (sinBox a) (Real.sin x) := by
  have h := ((hx.sub (hx.pow3.div (show (0:ℤ) < 6 by decide))).add
    ((hx.pow3.mul hx.pow2).div (show (0:ℤ) < 120 by decide))).sub
    ((hx.pow3.mul hx.pow2.pow2).div (show (0:ℤ) < 5040 by decide))
  apply widen h
  norm_num
  rw [show x^3*x^2 = x^5 by ring, show x^3*(x^2)^2 = x^7 by ring]
  exact (SmallRotor.sine7_sharp hs).trans (by norm_num)

theorem In.cos (hx : In a x) (hs : |x| ≤ 1/150) : In (cosBox a) (Real.cos x) := by
  have h := (((exactInt 1).sub (hx.pow2.div (show (0:ℤ) < 2 by decide))).add
    (hx.pow2.pow2.div (show (0:ℤ) < 24 by decide))).sub
    (hx.pow3.pow2.div (show (0:ℤ) < 720 by decide))
  apply widen h
  norm_num
  rw [show (x^2)^2 = x^4 by ring, show (x^3)^2 = x^6 by ring]
  simpa only [show (10:ℝ)^22 = 10000000000000000000000 by norm_num] using SmallRotor.cosine6_sharp hs

end TriOctagon.Boxes
