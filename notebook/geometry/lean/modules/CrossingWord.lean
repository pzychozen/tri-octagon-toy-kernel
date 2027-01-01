import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-! Order of crossings on two different lines. False is X and true is Y.
An event is a transverse line crossing. The start lies off both lines.
The bridge from a closed continuous curve to these events uses the
usual ray-count interpretation of winding, discussed in the note. -/
namespace TriOctagon.CrossingWord

def read (s : Bool × Bool) (event : Bool) : Bool × Bool :=
  if event then (s.1,s.2 ^^ s.1) else (!s.1,s.2)

def parity : List Bool → Bool
  | [] => false
  | a :: w => a ^^ parity w

/-- One pair for each earlier X and later Y. Count modulo two. -/
def pairs : List Bool → Bool
  | [] => false
  | a :: w => if a then pairs w else parity w ^^ pairs w

theorem stream (w : List Bool) (x y : Bool) :
    (w.foldl read (x,y)).2 = ((y ^^ (x && parity w)) ^^ pairs w) := by
  induction w generalizing x y with
  | nil => simp [pairs,parity]
  | cons a w ih =>
    cases a <;> simp only [List.foldl_cons,read,parity,pairs,Bool.false_eq_true,
      ite_false,ite_true,ih] <;> cases x <;> cases y <;> cases parity w <;> cases pairs w <;> rfl

theorem closed (w : List Bool) (evenY : parity w = false) (x : Bool) :
    (w.foldl read (x,false)).2 = pairs w := by rw [stream,evenY]; simp

theorem pair_count (w : List Bool) :
    parity w = decide (w.count true % 2 = 1) := by
  induction w with
  | nil => decide
  | cons a w ih =>
    cases a <;> apply Bool.eq_iff_iff.mpr <;> simp [parity,ih]
    omega

theorem four_states : Fintype.card (Bool × Bool) = 4 := by decide

theorem equal_counts_opposite :
    let a := [false,true,false,true]
    let b := [false,false,true,true]
    a.count false = b.count false ∧ a.count true = b.count true ∧
    pairs a = true ∧ pairs b = false := by decide

/-- If the second and fourth iterates differ, a system with at most three
states must cycle through all of them from the initial state. -/
theorem forced_cycle {S : Type} [Fintype S] (f : S → S) (s : S)
    (h : f (f s) ≠ f (f (f (f s)))) (small : Fintype.card S ≤ 3) :
    ∀ t, f (f (f t)) = t := by
  classical
  have h02 : s ≠ f (f s) := fun e => h (congrArg f (congrArg f e))
  have h13 : f s ≠ f (f (f s)) := fun e => h (congrArg f e)
  have h12 : f s ≠ f (f s) := fun e => h13 (e.trans (congrArg f e))
  have h23 : f (f s) ≠ f (f (f s)) := fun e => h (e.trans (congrArg f e))
  have h01 : s ≠ f s := fun e => h12 (congrArg f e)
  have cover : ∀ t, t = f s ∨ t = f (f s) ∨ t = f (f (f s)) := by
    intro t
    by_contra! bad
    let a : Finset S := {t, f s, f (f s), f (f (f s))}
    have c : a.card = 4 := by
      simp [a,bad.1,bad.2.1,bad.2.2,h12,h13,h23]
    have d := Finset.card_le_univ a
    omega
  have loop := ((cover s).resolve_left h01).resolve_left h02
  intro t
  rcases cover t with rfl | rfl | rfl
  · exact congrArg f loop.symm
  · exact congrArg f (congrArg f loop.symm)
  · exact congrArg f (congrArg f (congrArg f loop.symm))

/-- Reading 10 three times is the identity if reading 01 three times is.
On a finite state space, the last letter of a surjective block is bijective. -/
theorem reversed_cycle {S : Type} [Fintype S] (x y : S → S)
    (cycle : ∀ t, (y ∘ x) ((y ∘ x) ((y ∘ x) t)) = t) :
    ∀ t, (x ∘ y) ((x ∘ y) ((x ∘ y) t)) = t := by
  have onto : Function.Surjective y := fun t => ⟨x ((y ∘ x) ((y ∘ x) t)), cycle t⟩
  have inj : Function.Injective y := Finite.injective_iff_surjective.mpr onto
  intro t
  exact inj (cycle (y t))

/-- x reads 0 and y reads 1. Any deterministic final-output automaton giving
the specified labels to 0101, 01010101, 01101010 needs at least four states.
No correctness assumption is made on any other word, even the empty word. -/
theorem three_words {S : Type} [Fintype S] (x y : S → S) (s : S) (out : S → Bool)
    (pos : out ((y ∘ x) ((y ∘ x) s)) = true)
    (neg : out ((y ∘ x) ((y ∘ x) ((y ∘ x) ((y ∘ x) s)))) = false)
    (rev : out ((x ∘ y) ((x ∘ y) ((x ∘ y) ((y ∘ x) s)))) = true) :
    4 ≤ Fintype.card S := by
  by_contra! h
  have different : (y ∘ x) ((y ∘ x) s) ≠ (y ∘ x) ((y ∘ x) ((y ∘ x) ((y ∘ x) s))) := by
    intro e
    rw [e, neg] at pos
    contradiction
  have cycle := forced_cycle (y ∘ x) s different (by omega)
  have other := reversed_cycle x y cycle
  rw [cycle ((y ∘ x) s)] at neg
  rw [other ((y ∘ x) s), neg] at rev
  contradiction

theorem optimal_size {S : Type} [Fintype S] (x y : S → S) (s : S) (out : S → Bool)
    (correct : ∀ w : List Bool, w.count false % 2 = 0 → w.count true % 2 = 0 →
      out (w.foldl (fun q e => if e then y q else x q) s) = pairs w) :
    Fintype.card (Bool × Bool) ≤ Fintype.card S := by
  rw [four_states]
  apply three_words x y s out
  · exact correct [false,true,false,true] rfl rfl
  · exact correct [false,true,false,true,false,true,false,true] rfl rfl
  · exact correct [false,true,true,false,true,false,true,false] rfl rfl

end TriOctagon.CrossingWord
