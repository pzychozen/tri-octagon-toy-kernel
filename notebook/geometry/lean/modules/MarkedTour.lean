import CancelTurns
import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Basic
import Mathlib.Order.MinMax

/-! A single continuously followed bearing uses a 24-sector lift.
The mark of a step is its crossed boundary, counted modulo 24. -/
namespace TriOctagon.MarkedTour
open TwoFamilies CancelTurns

def marks (k : Int) : List Bool → List Int
  | [] => []
  | a::w => max k (hop k a) % 24 :: marks (hop k a) w

theorem count (k : Int) (w : List Bool) : (marks k w).length = w.length := by
  induction w generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [marks,List.length_cons,ih,List.length_cons]

theorem clean {k : Int} {w : List Bool} (nd : (marks k w).Nodup) : Stuck w := by
  intro p r e h
  subst w
  induction p generalizing k with
  | nil =>
    simp only [List.nil_append,marks,cancel,max_comm (hop k e) k] at nd
    exact (List.nodup_cons.mp nd).1 (by simp)
  | cons a _ ih =>
    rw [List.cons_append,marks] at nd
    exact ih (List.nodup_cons.mp nd).2

def run (k : Int) (up : Bool) : Nat → List Int
  | 0 => []
  | n+1 => k%24 :: run (if up then k+1 else k-1) up n

theorem mem_run {k v : Int} {up : Bool} {n : Nat} (h : v ∈ run k up n) :
    ∃ i : Nat, i < n ∧ v = (if up then k+i else k-i)%24 := by
  induction n generalizing k with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run,List.mem_cons] at h
    rcases h with h|h
    · exact ⟨0,by omega,by simpa using h⟩
    · obtain ⟨j,hj,rfl⟩ := ih h
      exact ⟨j+1,by omega,by cases up <;> simp <;> omega⟩

theorem fresh (k : Int) (up : Bool) (n : Nat) (h : n ≤ 24) : (run k up n).Nodup := by
  induction n generalizing k with
  | zero => simp [run]
  | succ n ih =>
    rw [run,List.nodup_cons]
    refine ⟨?_,ih _ (by omega)⟩
    intro mem
    obtain ⟨i,hi,eq⟩ := mem_run mem
    cases up <;> simp at eq <;> omega

theorem arc (k : Int) (a : Bool) (n : Nat) :
    marks k (alternating a n) =
      if decide (k%2=1) = a then run (k+1) true n else run k false n := by
  induction n generalizing k a with
  | zero => simp [marks,alternating,run]
  | succ n ih =>
    rw [alternating,marks,ih]
    have next : ((k+1)%2=1) ↔ k%2=0 := by omega
    have prev : ((k-1)%2=1) ↔ k%2=0 := by omega
    rcases (show k%2=0 ∨ k%2=1 by omega) with e|e <;> cases a <;>
      simp [hop,e,next,prev,run,max_eq_right (show k≤k+1 by omega),max_eq_left (show k-1≤k by omega)]

theorem unique_marks {k : Int} {w : List Bool} (lim : w.length ≤ 24) :
    (marks k w).Nodup ↔ Stuck w := by
  refine ⟨clean,?_⟩
  intro stop
  obtain ⟨e,n,rfl⟩ := terminal _ stop
  rw [alt_length] at lim
  rw [arc]
  split <;> exact fresh _ _ _ lim

theorem cover {k n : Int} {w : List Bool} (size : w.length = 24)
    (cl : walk w k - k = 12*n) :
    (marks k w).Nodup ↔ n.natAbs = 2 := by
  rw [unique_marks size.le]
  constructor
  · intro h
    have := length_closed (.done _) h cl
    omega
  · intro turns p r e h
    have red : Reduces w (p++r) := h.symm ▸ Reduces.erase p e r _ (.done _)
    have t := existence (p++r)
    have eq := length_closed (chain red t.1) t.2 cl
    have le := shrinks t.1
    rw [h] at size
    simp only [List.length_append,List.length_cons] at size le
    omega

end TriOctagon.MarkedTour
