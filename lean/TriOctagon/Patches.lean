module

public import TriOctagon.PairedGap
public import Mathlib.Tactic.FinCases

/-! Three-Way II. Patch index j=0 lies opposite panel 1. Label the two
heights by ±1. No continuous parameter is assigned to the patches. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Patches
open Shell PairedGap

abbrev Label := Panel × Bool
def face (x : Label) := patch (x.1+1) x.2
def R (x : Label) : Label := (x.1+1,x.2)
def S (x : Label) : Label := (-x.1,!x.2)
def flip (x : Label) : Label := (x.1,!x.2)
def turnOver (p : Point) := reflectHorizontal (reflectVertical p)
def link (x : Label) : Panel × Panel := (x.1,if x.2 then x.1+1 else x.1-1)

theorem rotate_place (j : Panel) (r u z : ℝ) :
    rotateC3 (place (j+1) r u z) = place (j+1+1) r u z := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j <;> norm_num [rotateC3,axis,turn,place,normal,Prod.ext_iff] <;>
    ring_nf <;> simp [h]
  all_goals constructor <;> ring

theorem reverse_place (j : Panel) (r u z : ℝ) :
    turnOver (place (j+1) r u z) = place (-j+1) r (-u) (-z) := by
  fin_cases j <;> norm_num [turnOver,reflectVertical,reflectHorizontal,place,normal,
    show (-2+1 : Fin 3) = 2 by decide,Prod.ext_iff] <;> ring_nf
  all_goals simp

theorem rotate_face (x : Label) : rotateC3 '' face x = face (R x) := by
  ext y
  constructor
  · rintro ⟨_,⟨t,u,ht,hu,rfl⟩,rfl⟩
    exact ⟨t,u,ht,hu,rotate_place _ _ _ _⟩
  · rintro ⟨t,u,ht,hu,rfl⟩
    exact ⟨_,⟨t,u,ht,hu,rfl⟩,rotate_place x.1 _ _ _⟩

theorem reverse_face (x : Label) : turnOver '' face x = face (S x) := by
  have h (z : ℝ) : Opening.sign (!x.2)*z = -(Opening.sign x.2*z) := by
    cases e : x.2 <;> simp [Opening.sign]
  ext y
  constructor
  · rintro ⟨_,⟨t,u,ht,hu,rfl⟩,rfl⟩
    refine ⟨t,-u,ht,by simpa using hu,?_⟩
    simp only [S,reverse_place,h]
  · rintro ⟨t,u,ht,hu,rfl⟩
    refine ⟨_,⟨t,-u,ht,by simpa using hu,rfl⟩,?_⟩
    simp only [S,reverse_place,h,neg_neg]

theorem action (x : Label) :
    R (R (R x)) = x ∧ S (S x) = x ∧ S (R (S x)) = R (R x) ∧
    flip (R x) = R (flip x) ∧ S (R x) ≠ R (S x) := by
  revert x; decide

theorem incidence (x : Label) :
    (link x).1 = x.1 ∧ (link x).1 ≠ (link x).2 ∧
    link (R x) = ((link x).1+1,(link x).2+1) ∧
    link (S x) = (-(link x).1,-(link x).2) := by
  revert x; decide

theorem ordered_pair (i j : Panel) (hne : i ≠ j) : ∃! x, link x = (i,j) := by
  unfold ExistsUnique
  revert i j; decide

def move (k : Panel) (b : Bool) (x : Label) : Label :=
  let y := if b then S x else x
  (y.1+k,y.2)

theorem normal_words (k : Panel) (b : Bool) (x : Label) :
    move k b x = R^[k.val] (if b then S x else x) := by
  revert k b x; decide

theorem regular (x y : Label) : ∃! g : Panel × Bool, move g.1 g.2 x = y := by
  unfold ExistsUnique
  revert x y; decide

end TriOctagon.Patches
