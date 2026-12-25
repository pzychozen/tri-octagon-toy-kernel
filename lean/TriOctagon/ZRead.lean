module

public import TriOctagon.ZClock

/-! The macro contribution and all three area components use a single evolving state. -/
@[expose] public section
namespace TriOctagon.ZRead
open Boxes Native Enclose Turning ZInterval ZSeed ZStep ZClock

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

abbrev Triple (α : Type) := α × α × α

noncomputable def amp (i : Fin 5) (q : State 3) : ℝ :=
  let t := Real.sqrt (‖q 0‖^2 + ‖q 1‖^2 + ‖q 2‖^2)
  0.618 * (t / (1+t)) * Real.exp (-0.577 * (i.val/10:ℝ)) * harmonic i
noncomputable def area (z v : ℂ) := z.re*v.im - z.im*v.re
noncomputable def observation (i : Fin 5) (q : State 3) : Triple ℝ :=
  (amp i q * Real.cos (angle i) + area (q 1) (q 2)/2,
   amp i q * Real.sin (angle i) + area (q 2) (q 0)/2,
   amp i q + area (q 0) (q 1)/2)

def total (x : Row) := plus (plus (size (x 0)) (size (x 1))) (size (x 2))
def ampB (i : Fin 5) (x : Row) :=
  let t := root (total x)
  times (times (times (over (int 618) 1000) (times t (invert (plus (int 1) t))))
    (power decayB i.val)) (carrier i)
def grid (i : Fin 5) := unpack (chain i.val)
def reading (i : Fin 5) : Triple Box :=
  let x := grid i
  let m := ampB i x
  (plus (times m (dx i)) (over (wedge (x 1) (x 2)) 2),
   plus (times m (dy i)) (over (wedge (x 2) (x 0)) 2),
   plus m (over (wedge (x 0) (x 1)) 2))

theorem norms (i : Fin 5) :
    0 ≤ (total (grid i)).lo ∧ 0 < (plus (int 1) (root (total (grid i)))).lo := by
  fin_cases i <;> decide +kernel

theorem amplitude {i : Fin 5} {q : State 3} (hq : Covers (grid i) q) :
    In (ampB i (grid i)) (amp i q) := by
  have ht := radical (((hq 0).size_bound.add (hq 1).size_bound).add (hq 2).size_bound) (norms i).1
  have hd := reciprocal ((show In (int 1) 1 by simpa using exactInt 1).add ht) (norms i).2
  have hc : In (over (int 618) 1000) 0.618 := by norm_num [In,over,int,S]
  unfold amp
  rw [show -0.577 * (i.val/10:ℝ) = (i.val:ℝ) * (-0.0577) by ring,Real.exp_natCast_mul]
  simp only [div_eq_mul_inv]
  exact ((hc.mul (ht.mul hd)).mul (ZInterval.pow decay_bound i.val)).mul (clock i)

def Inside (b : Triple Box) (z : Triple ℝ) := In b.1 z.1 ∧ In b.2.1 z.2.1 ∧ In b.2.2 z.2.2

theorem readout {i : Fin 5} {q : State 3} (hq : Covers (grid i) q) :
    Inside (reading i) (observation i q) := by
  have hm := amplitude hq
  have hw (j k : ZMod 3) :
      In (over (wedge (grid i j) (grid i k)) 2) (area (q j) (q k)/2) := by
    simpa only [Int.cast_ofNat,wedge,area] using
      (((hq j).1.mul (hq k).2).sub ((hq j).2.mul (hq k).1)).div (show (0:ℤ) < 2 by decide)
  exact ⟨(hm.mul (directions i).1).add (hw 1 2), (hm.mul (directions i).2).add (hw 2 0),
    hm.add (hw 0 1)⟩

theorem uniform {e g l : ℝ} {k : Wells 3} (p : Config e g l k)
    {q : State 3} (hq : Near q) (i : Fin 5) :
    Inside (reading i) (observation i ((step e g l k)^[i.val] q)) :=
  readout (covers_chain p hq (Nat.le_of_lt_succ i.isLt))

end TriOctagon.ZRead
