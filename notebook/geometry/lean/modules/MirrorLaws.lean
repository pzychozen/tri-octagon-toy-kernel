import Std

/- Algebraic identities for the two faces of a vesica and the folded pair of
   unit diameters. Lean 4.37.0-rc2, Std. The trigonometric parametrisation,
   the dynamical system and the sampled entrance times are outside this file. -/
namespace VesicaMirrors
open Lean.Grind Std
section Ring
variable {R : Type} [CommRing R]

def det (a b c d : R) := a*d - b*c

theorem reflect_det (a b c d : R) :
    det a (-b) c (-d) = -det a b c d := by unfold det; grind

theorem same_squares (a b c : R) :
    (-a)*(-a) + (-b)*(-b) + (-c)*(-c) = a*a + b*b + c*c := by grind

theorem opposite_linear (a b c : R) :
    2*(-b) - ((-a)+(-c)) = -(2*b-(a+c)) ∧
    (-c)-(-a) = -(c-a) := by grind

theorem reflected_root (x y a b : R)
    (h : x*x-y*y = a) (k : 2*x*y = b) :
    x*x-(-y)*(-y) = a ∧ 2*x*(-y) = -b := by grind

-- A distance from a face centroid is expressed in units of R / sqrt 12.
-- The two squared distances are r + 1 - 2y and r + 1 + 2y, r = x² + y².
theorem radius_sum (r y : R) :
    (r+1-2*y)+(r+1+2*y) = 2+2*r := by grind

-- M(u) = (4+2u)/(3(4+u)²).  Compare to 2/25 with denominators cleared.
theorem midpoint_gap (u : R) :
    6*(4+u)*(4+u)-25*(4+2*u) = (u-1)*(6*u+4) := by grind

theorem ceiling_loss (u : R) :
    (4+u)*(4+u)-4*(4+2*u) = u*u := by grind

-- A=(x,y,0), B=(x,-cy,sy).  c²+s²=1.  The four points are A, B, -A, -B.
def nearSq (x y c s : R) := (x-x)^2 + (y+c*y)^2 + (s*y)^2
def farSq (x y c s : R) := (x+x)^2 + (y-c*y)^2 + (s*y)^2

theorem folded_norm (x y c s : R) (h : c*c+s*s=1) :
    x*x + (-c*y)^2 + (s*y)^2 = x*x + y*y := by
  have ht := congrArg (fun a => a*y*y) h
  grind

theorem chords (x y c s : R) (h : c*c+s*s=1) :
    nearSq x y c s = 2*y*y*(1+c) ∧
    farSq x y c s = 4*x*x+2*y*y*(1-c) := by
  have ht := congrArg (fun a => a*y*y) h
  unfold nearSq farSq
  grind

theorem chord_difference (x y c s : R) :
    farSq x y c s - nearSq x y c s = 4*(x*x-c*y*y) := by
  unfold nearSq farSq
  grind

theorem square_suffices (x y c s : R) (h : x*x=c*y*y) :
    farSq x y c s = nearSq x y c s := by
  have a := chord_difference x y c s
  grind

theorem folded_halfway :
    nearSq (0:Int) 1 0 1 = 2 ∧ farSq (0:Int) 1 0 1 = 2 := by decide

theorem flat_halfway :
    nearSq (0:Int) 1 1 0 = 4 ∧ farSq (0:Int) 1 1 0 = 0 := by decide
end Ring

section Order
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem worse_face (r y : R) (h : 0 < r) :
    1 < r+1-2*y ∨ 1 < r+1+2*y := by grind

theorem strict_loss (u : R) (h : 1 < u) :
    25*(4+2*u) < 6*(4+u)*(4+u) := by
  have a : 0 < u-1 := by grind
  have b : 0 < 6*u+4 := by grind
  have e := midpoint_gap u
  have f := OrderedRing.mul_pos a b
  grind

theorem unique_balance (r y : R) (h : 0 < r) :
    let u := r+1-2*y
    let v := r+1+2*y
    25*(4+2*u) < 6*(4+u)*(4+u) ∨ 25*(4+2*v) < 6*(4+v)*(4+v) := by
  rcases worse_face r y h with a|a
  · exact Or.inl (strict_loss _ a)
  · exact Or.inr (strict_loss _ a)

theorem equal_chords_iff (x y c s : R) :
    farSq x y c s = nearSq x y c s ↔ x*x = c*y*y := by
  have a := chord_difference x y c s
  constructor
  · intro e
    grind
  · exact square_suffices x y c s
end Order

-- The U and H predicates describe membership at each tick.
-- These assumptions must be verified separately for any concrete update.
def FirstAt (P : Nat → Prop) (n : Nat) : Prop :=
  P n ∧ ∀ k, k < n → ¬P k

theorem first_reflected {U H : Nat → Prop} {n : Nat}
    (flip : ∀ i, U i ↔ H i) (a : FirstAt U n) : FirstAt H n := by
  exact ⟨(flip n).mp a.1,fun k hk p => a.2 k hk ((flip k).mpr p)⟩

theorem adjacent_if_crossing {U H : Nat → Prop} {n m : Nat}
    (disjoint : ∀ i, U i → ¬H i)
    (forward : ∀ i, U i → H (i+1)) (backward : ∀ i, H i → U (i+1))
    (a : FirstAt U n) (b : FirstAt H m) : m = n+1 ∨ n = m+1 := by
  have ha : ¬ n+1 < m := fun k => b.2 _ k (forward n a.1)
  have hb : ¬ m+1 < n := fun k => a.2 _ k (backward m b.1)
  have hc : n ≠ m := by
    intro e
    subst m
    exact disjoint n a.1 b.1
  omega

#print axioms adjacent_if_crossing
#print axioms equal_chords_iff

#print axioms unique_balance
#print axioms square_suffices
end VesicaMirrors
