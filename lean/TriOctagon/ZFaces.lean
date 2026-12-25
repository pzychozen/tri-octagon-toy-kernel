module

public import TriOctagon.ZBand

/-! Enclose all twelve section vertices, not just an inscribed or circumscribed circle. -/
@[expose] public section
namespace TriOctagon.ZFaces
open Boxes ZSeed ZInterval ZRead ZBand ZClock Enclose

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

def Bounds (b : Cell) (x : XY) := In b.1 x.1 ∧ In b.2 x.2
def dirs (i : Fin 6) : Cell :=
  ![(int 0,int (-1)),(slopeB,neg halfB),(slopeB,halfB),(int 0,int 1),
    (neg slopeB,halfB),(neg slopeB,neg halfB)] i

theorem ray_bounds (i : Fin 6) : Bounds (dirs i) (ray i) := by
  have hz : In (int 0) 0 := by simpa using exactInt 0
  have ho : In (int 1) 1 := by simpa using exactInt 1
  have hn : In (int (-1)) (-1) := by simpa using exactInt (-1)
  have hh : In halfB (1/2) := by norm_num [In,halfB,int,over,S]
  have hs : In slopeB (sqrtThree/2) := by
    simpa [slopeB] using sqrtThree_bound.div (show (0:ℤ) < 2 by decide)
  fin_cases i
  · exact ⟨hz,hn⟩
  · exact ⟨hs,negative hh⟩
  · exact ⟨hs,hh⟩
  · exact ⟨hz,ho⟩
  · exact ⟨negative hs,hh⟩
  · exact ⟨negative hs,negative hh⟩

def etaB (z : Box) := over (minus (int 1) (times z (invert hB))) 2
def corner (i j : Fin 6) (z : Box) :=
  let t := etaB z
  sum (scale (times (minus (int 1) t) aB) (dirs i)) (scale (times t aB) (dirs (i+j)))

theorem corners {z : ℝ} {b : Box} (hz : In b z) (i j : Fin 6) :
    Bounds (corner i j b) (vertex i j z) := by
  have ho : In (int 1) 1 := by simpa using exactInt 1
  have ht : In (etaB b) (eta z) := by
    simpa [eta,etaB,div_eq_mul_inv] using
      (ho.sub (hz.mul (reciprocal h_bound (by decide +kernel)))).div (show (0:ℤ) < 2 by decide)
  have hp := (ho.sub ht).mul a_bound
  have hq := ht.mul a_bound
  exact ⟨(hp.mul (ray_bounds i).1).add (hq.mul (ray_bounds (i+j)).1),
    (hp.mul (ray_bounds i).2).add (hq.mul (ray_bounds (i+j)).2)⟩

def lt (b c : Box) := b.hi < c.lo
instance (b c : Box) : Decidable (lt b c) := by unfold lt; infer_instance
theorem less {b c : Box} {x y : ℝ} (hb : In b x) (hc : In c y) (t : lt b c) : x < y := by
  apply lt_of_mul_lt_mul_right _ positive.le
  exact (hb.2.trans_lt (show (b.hi:ℝ) < c.lo by exact_mod_cast (show b.hi < c.lo from t))).trans_le hc.1

def flat (b : Triple Box) : Cell := (b.1,b.2.1)
theorem plane {b : Triple Box} {z : Point} (hz : Inside b z) :
    Bounds (flat b) (xy z) := ⟨hz.1,hz.2.1⟩

theorem determinant {b c : Cell} {p q : XY} (hb : Bounds b p) (hc : Bounds c q) :
    In (wedge b c) (det p q) :=
  (hb.1.mul hc.2).sub (hb.2.mul hc.1)

theorem first {z : Point} (hz : Inside (reading 1) z) : z ∈ interior band := by
  have hl := corners hz.2.2 1 2
  have hr := corners hz.2.2 2 1
  have hx := determinant (plane hz) hr
  have hy := determinant hl (plane hz)
  have o : In (int 0) 0 := by simpa using exactInt 0
  apply inside
  exact ⟨less (negative h_bound) hz.2.2 (by decide +kernel),
    less hz.2.2 h_bound (by decide +kernel), less o hx (by decide +kernel),
    less o hy (by decide +kernel), less (hx.add hy) (determinant hl hr) (by decide +kernel)⟩

end TriOctagon.ZFaces
