module

public import TriOctagon.ZInterval
public import TriOctagon.Turning

/-! Uniform enclosure of the native step on the CZ-03 parameter rectangle. -/
@[expose] public section
namespace TriOctagon.ZStep
open Boxes Native Bearings Enclose ZInterval Turning

def center (i : ZMod 3) : ℤ := if i = 0 then 2 else if i = 1 then 3 else 4
structure Config (e g l : ℝ) (k : Wells 3) : Prop where
  eps : |e - 0.1| ≤ 1/10^8
  graph : |g - 0.2| ≤ 1/10^8
  angle : |l - 0.17| ≤ 1/10^8
  wells : ∀ i, |k i - center i| ≤ 1/10^8

def eb := pad (over (int 1) 10)
def gb := pad (over (int 2) 10)
def lb := pad (over (int 17) 100)
def half (x : Row) : Row := fun i =>
  let k := pad (int (center i))
  let a := minus (plus (int 1) (times eb (minus k (size (x i))))) (times (int 2) gb)
  sum (scale a (x i)) (scale gb (sum (x (i-1)) (x (i+1))))
def swing (a : Cell) (s : Box) : Cell :=
  (minus (times a.1 (cosine s)) (times a.2 (sine s)),
   plus (times a.1 (sine s)) (times a.2 (cosine s)))
-- Factor the triple sine and normalize only after taking the signed area.
def interaction (a b : Cell) :=
  let t := times (wedge a b) (times (invSize a) (invSize b))
  times t (minus (int 3) (times (int 4) (sq t)))

theorem interaction_bound {a b : Cell} {z w : ℂ} (ha : Holds a z) (hb : Holds b w)
    (h : 0 < (size a).lo) (k : 0 < (size b).lo) : In (interaction a b) (pair z w) := by
  have hi : In (invSize a) ‖z‖⁻¹ :=
    InverseRoot.bounds pos h ha.size_bound rfl (norm_nonneg _)
  have hj : In (invSize b) ‖w‖⁻¹ :=
    InverseRoot.bounds pos k hb.size_bound rfl (norm_nonneg _)
  have ht : In (times (wedge a b) (times (invSize a) (invSize b))) (Real.sin (w.arg-z.arg)) := by
    rw [Real.sin_sub,Complex.cos_arg (ha.nonzero h),Complex.cos_arg (hb.nonzero k),
      Complex.sin_arg,Complex.sin_arg]
    convert ((ha.1.mul hb.2).sub (ha.2.mul hb.1)).mul (hi.mul hj) using 1
    · rfl
    · ring
  rw [Native.pair,Real.sin_three_mul]
  convert ht.mul ((exactInt 3).sub ((exactInt 4).mul ht.pow2)) using 1
  · rfl
  · push_cast
    ring

def finish (v : Row) : Row := fun i =>
  let p := fun j => interaction (v i) (v j)
  swing (v i) (times lb (plus (p (i-1)) (p (i+1))))
def middle (x : V) := unpack (pack (half (unpack x)))
def nextRow (x : V) := pack (finish (middle x))
def safe (x : V) := ∀ i, 0 < (size (middle x i)).lo
instance (x : V) : Decidable (safe x) := by unfold safe; infer_instance

variable {e g l : ℝ} {k : Wells 3} {x : V} {q : State 3}

theorem prestage (p : Config e g l k) (hx : Covers (unpack x) q) :
    Covers (middle x) (pre e g k q) := by
  have he : In eb e := nearby (by norm_num [In,S,over,int] : In (over (int 1) 10) 0.1) p.eps
  have hg : In gb g := nearby (by norm_num [In,S,over,int] : In (over (int 2) 10) 0.2) p.graph
  rw [middle,unpack_pack]
  intro i
  have hk := nearby (exactInt (center i)) (p.wells i)
  have ha := ((exactInt 1).add (he.mul (hk.sub (hx i).size_bound))).sub ((exactInt 2).mul hg)
  unfold pre lap
  convert ((hx i).scaled ha).add (((hx (i-1)).add (hx (i+1))).scaled hg) using 1
  · rfl
  · push_cast
    ring

theorem swing_bounds {a : Cell} {s : Box} {z : ℂ} {t : ℝ}
    (ha : Holds a z) (ht : In s t) (hs : |t| ≤ 0.35) :
    Holds (swing a s) (turn z t) := by
  simp only [Holds,swing,turn,show Complex.exp ((t:ℂ)*Complex.I) = rotor t from rfl,
    Complex.mul_re,Complex.mul_im,(rotor_coord t).1,(rotor_coord t).2]
  exact ⟨(ha.1.mul (cosBound ht hs)).sub (ha.2.mul (sinBound ht hs)),
    (ha.1.mul (sinBound ht hs)).add (ha.2.mul (cosBound ht hs))⟩

theorem small_kick (p : Config e g l k) (v : State 3) (i : ZMod 3) :
    |kick l v i| ≤ 0.35 := by
  have hl : |l| ≤ 0.175 := by rw [abs_le]; constructor <;> linarith [abs_le.mp p.angle]
  rw [kick, abs_mul]
  apply le_trans (mul_le_mul hl (abs_add_le _ _) (abs_nonneg _) (by norm_num))
  unfold pair
  linarith [Real.abs_sin_le_one (3*((v (i-1)).arg-(v i).arg)),
    Real.abs_sin_le_one (3*((v (i+1)).arg-(v i).arg))]

theorem full_step (p : Config e g l k) (hx : Covers (unpack x) q) (h : safe x) :
    Covers (unpack (nextRow x)) (step e g l k q) := by
  have hl : In lb l := nearby (by norm_num [In,S,over,int] : In (over (int 17) 100) 0.17) p.angle
  rw [nextRow,unpack_pack]
  intro i
  have hh := prestage p hx
  apply swing_bounds (hh i) _ (small_kick p _ _)
  have hv (j) := interaction_bound (hh i) (hh j) (h i) (h j)
  exact hl.mul ((hv (i-1)).add (hv (i+1)))

end TriOctagon.ZStep
