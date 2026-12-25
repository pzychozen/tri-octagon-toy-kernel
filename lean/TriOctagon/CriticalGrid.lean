module

public import TriOctagon.FlipHost

/-! Variable-precision enclosure of the same formal scalar expressions as the M2
proof. All interval endpoints are integers. The scale is a positive integer. -/
@[expose] public section
namespace TriOctagon.CriticalGrid
open Strip
open FlipArithmetic (Site U E val)

def over (a : Cell) (n : ℤ) : Cell := (a.1/n,a.2/n+1)
def rootAt (s n : ℤ) := (Nat.sqrt ((n*s).toNat) : ℤ)
def root (s : ℤ) (a : Cell) : Cell := (rootAt s a.1,rootAt s a.2+1)
def inv (s : ℤ) (a : Cell) : Cell := (s^2/a.2,s^2/a.1+1)

variable {s : ℤ} {x : ℝ} {a : Cell}

theorem outward {n : ℤ} (hn : 0 < n) (h : In a (x*n)) : In (over a n) x := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    exact le_trans (by exact_mod_cast Int.ediv_mul_le a.1 hn.ne' :
      ((a.1/n:ℤ):ℝ)*n ≤ a.1) h.1
  · apply (mul_le_mul_iff_left₀ hp).mp
    exact le_trans h.2 (by exact_mod_cast (Int.lt_ediv_add_one_mul_self a.2 hn).le :
      (a.2:ℝ) ≤ ((a.2/n+1:ℤ):ℝ)*n)

theorem bracket (hs : 0 < s) {n : ℤ} (hn : 0 ≤ n) :
    rootAt s n ^ 2 ≤ n*s ∧ n*s < (rootAt s n + 1)^2 := by
  have hh := Int.toNat_of_nonneg (mul_nonneg hn hs.le)
  obtain ⟨h₁,h₂⟩ := (Nat.eq_sqrt' (n := (n*s).toNat)).mp rfl
  exact ⟨le_trans (by unfold rootAt; exact_mod_cast h₁ :
    rootAt s n ^ 2 ≤ ((n*s).toNat:ℤ)) hh.le, lt_of_le_of_lt hh.ge
    (by unfold rootAt; exact_mod_cast h₂ : ((n*s).toNat:ℤ) < (rootAt s n + 1)^2)⟩

theorem sqrt (hs : 0 < s) (ha : 0 ≤ a.1) (hx : In a (x*s)) :
    In (root s a) (Real.sqrt x*s) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hn := (show (0:ℝ) ≤ a.1 by exact_mod_cast ha).trans hx.1
  have hu : 0 ≤ a.2 := by exact_mod_cast hn.trans hx.2
  have he : (Real.sqrt x*s)^2 = x*s*s := by
    rw [mul_pow,Real.sq_sqrt (nonneg_of_mul_nonneg_left hn hp)]
    ring
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hp.le)
    rw [he]
    exact le_trans (by unfold root; exact_mod_cast (bracket hs ha).1 :
      ((root s a).1:ℝ)^2 ≤ a.1*(s:ℝ)) (mul_le_mul_of_nonneg_right hx.1 hp.le)
  · have : (0:ℤ) ≤ (root s a).2 := by unfold root rootAt; dsimp; positivity
    apply le_of_sq_le_sq _ (by exact_mod_cast this)
    rw [he]
    refine le_trans (mul_le_mul_of_nonneg_right hx.2 hp.le) ?_
    unfold root
    exact_mod_cast (bracket hs hu).2.le

theorem reciprocal (hs : 0 < s) (ha : 0 < a.1) (hx : In a (x*s)) :
    In (inv s a) (x⁻¹*s) := by
  have hn := (show (0:ℝ) < a.1 by exact_mod_cast ha).trans_le hx.1
  have hh : 0 < a.2 := by exact_mod_cast hn.trans_le hx.2
  have hp := pos_of_mul_pos_left hn (by exact_mod_cast hs.le : (0:ℝ) ≤ s)
  have eq : x⁻¹*s*(x*s) = (s:ℝ)^2 := by field_simp
  have h0 : 0 ≤ (inv s a).1 := Int.ediv_nonneg (sq_nonneg _) hh.le
  have h1 : 0 ≤ (inv s a).2 := add_nonneg (Int.ediv_nonneg (sq_nonneg _) ha.le) (by decide)
  constructor
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans (mul_le_mul_of_nonneg_left hx.2
      (by exact_mod_cast h0 : (0:ℝ) ≤ (inv s a).1)) ?_
    simp only [inv]
    exact_mod_cast Int.ediv_mul_le (s^(2:ℕ)) hh.ne'
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1
      (by exact_mod_cast h1 : (0:ℝ) ≤ (inv s a).2))
    simp only [inv]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (s^(2:ℕ)) ha).le

structure Range where
  v : Cell
  ok : Bool

def evaluate (s : ℤ) (b : Site → Cell) : E → Range
  | .coord i => ⟨b i,true⟩
  | .rat n d => ⟨over (n*s,n*s) d,decide (0 < d)⟩
  | .add x y => ⟨plus (evaluate s b x).v (evaluate s b y).v,(evaluate s b x).ok && (evaluate s b y).ok⟩
  | .sub x y =>
    let a := (evaluate s b x).v
    let c := (evaluate s b y).v
    ⟨(a.1-c.2,a.2-c.1),(evaluate s b x).ok && (evaluate s b y).ok⟩
  | .mul x y => ⟨over (times (evaluate s b x).v (evaluate s b y).v) s,(evaluate s b x).ok && (evaluate s b y).ok⟩
  | .inv x => ⟨inv s (evaluate s b x).v,(evaluate s b x).ok && decide (0 < (evaluate s b x).v.1)⟩
  | .sqrt x => ⟨root s (evaluate s b x).v,(evaluate s b x).ok && decide (0 ≤ (evaluate s b x).v.1)⟩

theorem sound {u : U} {b : Site → Cell} (hs : 0 < s) (h : ∀ i, In (b i) (u i*s)) (e : E) :
    (evaluate s b e).ok = true → In (evaluate s b e).v (val u e*s) := by
  induction e with
  | coord i => exact fun _ => h i
  | rat n d =>
    simp only [evaluate,val,decide_eq_true_eq]
    intro hd
    apply outward hd
    have hh : (0:ℝ) < d := by exact_mod_cast hd
    rw [show (n:ℝ)/d*s*d = n*s by field_simp]
    simp [In]
  | add x y hx hy =>
    simp only [evaluate,val,Bool.and_eq_true,add_mul]
    exact fun h => (hx h.1).plus (hy h.2)
  | sub x y hx hy =>
    simp only [evaluate,val,Bool.and_eq_true,sub_mul]
    rintro ⟨h₁,h₂⟩
    simp only [In,Int.cast_sub]
    exact ⟨sub_le_sub (hx h₁).1 (hy h₂).2,sub_le_sub (hx h₁).2 (hy h₂).1⟩
  | mul x y hx hy =>
    simp only [evaluate,val,Bool.and_eq_true]
    rintro ⟨h₁,h₂⟩
    apply outward hs
    rw [mul_assoc (val u x * val u y),mul_mul_mul_comm]
    exact (hx h₁).times (hy h₂)
  | inv x hx =>
    simp only [evaluate,val,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => reciprocal hs h.2 (hx h.1)
  | sqrt x hx =>
    simp only [evaluate,val,Bool.and_eq_true,decide_eq_true_eq]
    exact fun h => sqrt hs h.2 (hx h.1)

def enclosed (s : ℤ) (b : Site → Cell) (e : E) (t : ℤ) (a : Cell) :=
  (evaluate s b e).ok = true ∧ a.1*s ≤ (evaluate s b e).v.1*t ∧ (evaluate s b e).v.2*t ≤ a.2*s
instance (s : ℤ) (b : Site → Cell) (e : E) (t : ℤ) (a : Cell) :
    Decidable (enclosed s b e t a) := by unfold enclosed; infer_instance

theorem enclose {u : U} {b : Site → Cell} (hs : 0 < s) (h : ∀ i, In (b i) (u i*s))
    {e : E} {t : ℤ} (ht : 0 < t) (hc : enclosed s b e t a) : In a (val u e*t) := by
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hq : (0:ℝ) < t := by exact_mod_cast ht
  obtain ⟨hl,hu⟩ := sound hs h e hc.1
  constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> rw [mul_right_comm (val u e)]
  · exact le_trans (by exact_mod_cast hc.2.1 :
      (a.1:ℝ)*s ≤ (evaluate s b e).v.1*(t:ℝ)) (mul_le_mul_of_nonneg_right hl hq.le)
  · exact le_trans (mul_le_mul_of_nonneg_right hu hq.le)
      (by exact_mod_cast hc.2.2 : ((evaluate s b e).v.2:ℝ)*t ≤ a.2*(s:ℝ))

end TriOctagon.CriticalGrid
