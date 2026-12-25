module

public import TriOctagon.InverseRoot
public import TriOctagon.Boxes
public import TriOctagon.Overlap
public import TriOctagon.Graph

/-! Real and imaginary enclosures of an actual native update.
The positivity guard is evaluated at every simultaneous prestage. -/
@[expose] public section
namespace TriOctagon.Enclose
open Boxes Native Bearings

abbrev Cell := Box × Box
abbrev Row := ZMod 3 → Cell
def Holds (a : Cell) (z : ℂ) := In a.1 z.re ∧ In a.2 z.im
def Covers (x : Row) (z : State 3) := ∀ i, Holds (x i) (z i)
def sum (a b : Cell) : Cell := (plus a.1 b.1,plus a.2 b.2)
def diff (a b : Cell) : Cell := (minus a.1 b.1,minus a.2 b.2)
def scale (s : Box) (a : Cell) : Cell := (times s a.1, times s a.2)
def size (a : Cell) := plus (sq a.1) (sq a.2)
def wedge (a b : Cell) := minus (times a.1 b.2) (times a.2 b.1)
def invSize (a : Cell) : Box :=
  ⟨InverseRoot.low S (size a).hi,InverseRoot.low S (size a).lo+1⟩
def unit (a : Cell) := scale (invSize a) a
def pairBox (a b : Cell) :=
  let t := wedge (unit a) (unit b)
  minus (times (int 3) t) (times (int 4) (cube t))
def kickBox (x : Row) (i : ZMod 3) :=
  over (plus (pairBox (x i) (x (i-1))) (pairBox (x i) (x (i+1)))) 300
def rotated (a : Cell) (t : Box) : Cell :=
  (minus (times a.1 (cosBox t)) (times a.2 (sinBox t)),
   plus (times a.1 (sinBox t)) (times a.2 (cosBox t)))
def well (i : ZMod 3) :=
  if i = 0 then over (int 999) 1000 else if i = 1 then int 1 else over (int 1001) 1000
def stage (x : Row) : Row := fun i =>
  let g := diff (sum (x (i-1)) (x (i+1))) (scale (int 2) (x i))
  sum (sum (x i) (scale (over (minus (well i) (size (x i))) 10) (x i)))
    (scale (over (int 1) 60) g)
def advance (x : Row) : Row := fun i => rotated (stage x i) (kickBox (stage x) i)
def ok (x : Row) := ∀ i, 0 < (size (stage x i)).lo
instance (x : Row) : Decidable (ok x) := by unfold ok; infer_instance

variable {a b : Cell} {z w : ℂ} {s : Box} {t : ℝ}

theorem Holds.add (ha : Holds a z) (hb : Holds b w) : Holds (sum a b) (z+w) :=
  ⟨ha.1.add hb.1,ha.2.add hb.2⟩
theorem Holds.sub (ha : Holds a z) (hb : Holds b w) : Holds (diff a b) (z-w) :=
  ⟨ha.1.sub hb.1,ha.2.sub hb.2⟩
theorem Holds.scaled (ha : Holds a z) (hs : In s t) : Holds (Enclose.scale s a) (t*z) := by
  simpa [Holds,Enclose.scale] using And.intro (hs.mul ha.1) (hs.mul ha.2)
theorem Holds.size_bound (ha : Holds a z) : In (Enclose.size a) (‖z‖^2) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  exact (ha.1.mul ha.1).add (ha.2.mul ha.2)
theorem Holds.nonzero (ha : Holds a z) (h : 0 < (size a).lo) : z ≠ 0 := by
  have hh := (show (0:ℝ) < (size a).lo by exact_mod_cast h).trans_le ha.size_bound.1
  intro e
  simp [e] at hh
theorem Holds.unit_bound (ha : Holds a z) (h : 0 < (size a).lo) :
    In (Enclose.unit a).1 (Real.cos z.arg) ∧ In (Enclose.unit a).2 (Real.sin z.arg) := by
  have hi : In (invSize a) ‖z‖⁻¹ :=
    InverseRoot.bounds pos h ha.size_bound rfl (norm_nonneg _)
  rw [Complex.cos_arg (ha.nonzero h),Complex.sin_arg]
  simpa [Enclose.unit,scale,div_eq_mul_inv,mul_comm] using And.intro (hi.mul ha.1) (hi.mul ha.2)

theorem Holds.pair (ha : Holds a z) (hb : Holds b w) (h : 0 < (size a).lo)
    (k : 0 < (size b).lo) : In (pairBox a b) (Native.pair z w) := by
  have ht : In (wedge (unit a) (unit b)) (Real.sin (w.arg-z.arg)) := by
    rw [Real.sin_sub,mul_comm (Real.sin w.arg),mul_comm (Real.cos w.arg)]
    exact ((ha.unit_bound h).1.mul (hb.unit_bound k).2).sub ((ha.unit_bound h).2.mul (hb.unit_bound k).1)
  rw [Native.pair,Real.sin_three_mul]
  simpa only [pairBox,Int.cast_ofNat] using (((exactInt 3).mul ht).sub ((exactInt 4).mul ht.pow3))

theorem Holds.rotate (ha : Holds a z) (ht : In s t) (hs : |t| ≤ 1/150) :
    Holds (rotated a s) (turn z t) := by
  simp only [Holds,rotated,turn,show Complex.exp ((t:ℂ)*Complex.I) = rotor t from rfl,Complex.mul_re,Complex.mul_im,
    (rotor_coord t).1,(rotor_coord t).2]
  exact ⟨(ha.1.mul (ht.cos hs)).sub (ha.2.mul (ht.sin hs)),
    (ha.1.mul (ht.sin hs)).add (ha.2.mul (ht.cos hs))⟩

theorem wells (i : ZMod 3) : In (well i) (phaseWells i) := by
  unfold well phaseWells
  split
  · simpa only [Int.cast_ofNat] using (exactInt 999).div (show (0:ℤ) < 1000 by decide)
  split
  · simpa using exactInt 1
  · simpa only [Int.cast_ofNat] using (exactInt 1001).div (show (0:ℤ) < 1000 by decide)

variable {x : Row} {q : State 3}

theorem Covers.stage (hx : Covers x q) :
    Covers (Enclose.stage x) (pre (1/10) (1/60) phaseWells q) := by
  intro i
  have h₂ : Holds (scale (int 2) (x i)) (2*q i) := by simpa using (hx i).scaled (exactInt 2)
  have hg := (((hx (i-1)).add (hx (i+1))).sub h₂).scaled
    ((exactInt 1).div (show (0:ℤ) < 60 by decide))
  have he := (hx i).scaled (((wells i).sub (hx i).size_bound).div (show (0:ℤ) < 10 by decide))
  unfold pre lap
  convert ((hx i).add he).add hg using 1
  · rfl
  · push_cast
    ring

theorem small (v : State 3) (i : ZMod 3) : |kick (1/300) v i| ≤ 1/150 := by
  unfold kick pair
  have h (t : ℝ) := abs_le.mp (Real.abs_sin_le_one t)
  generalize 3*((v (i-1)).arg-(v i).arg) = a
  generalize 3*((v (i+1)).arg-(v i).arg) = b
  rw [abs_le]
  constructor <;> linarith [h a,h b]

theorem Covers.advance (hx : Covers x q) (ho : ok x) :
    Covers (Enclose.advance x) (phaseStep q) := by
  intro i
  apply (hx.stage i).rotate _ (small _ i)
  have h (j : ZMod 3) := (hx.stage i).pair (hx.stage j) (ho i) (ho j)
  simp only [kick,kickBox]
  simpa only [Int.cast_ofNat,div_eq_mul_inv,one_mul,mul_comm] using
    ((h (i-1)).add (h (i+1))).div (show (0:ℤ) < 300 by decide)

end TriOctagon.Enclose
