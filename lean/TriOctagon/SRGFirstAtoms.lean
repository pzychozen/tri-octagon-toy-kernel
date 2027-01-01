module

public import TriOctagon.SRGClosest
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exactly when the first shared height uses atoms

A composite least length puts the longer outer side strictly between
the first two possible products of nonunits. At a prime least length,
every split at the first shared height has a reducible length.
-/

@[expose] public section
namespace TriOctagon.SRGFirstAtoms

open TriOctagon.SRGHilbert TriOctagon.SRGShared TriOctagon.SRGClosest

/-- The same height occurs on two different radii using only atoms. -/
def AtomShared (k : ℕ) (h : ℝ) : Prop :=
  ∃ a b c d : ℕ, (a,b) ∈ fiber k h ∧ (c,d) ∈ fiber k h ∧ a+b < c+d ∧
    Atom k a ∧ Atom k b ∧ Atom k c ∧ Atom k d

variable {k u v a b n : ℕ} {h : ℝ}

private theorem admissible (hk : 0 < k) (hn : 0 < n) : Nonunit k (L k n) :=
  ⟨by unfold L; have := Nat.mul_pos hk hn; omega,n,rfl⟩

private theorem first_or_later (ha : Nonunit k a) : a = k+1 ∨ 2*k+1 ≤ a := by
  obtain ⟨gt,i,rfl⟩ := ha
  by_cases hi : i ≤ 1
  · interval_cases i <;> simp_all [Nat.add_comm]
  · have bound := Nat.mul_le_mul_left k (show 2 ≤ i by omega)
    omega

/-- The smallest possible nontrivial products are consecutive as products,
even though admissible lengths may lie strictly between them. -/
theorem atom_in_gap (hn : Nonunit k n) (lo : (k+1)^2 < n)
    (hi : n < (k+1)*(2*k+1)) : Atom k n := by
  refine ⟨hn,?_⟩
  rintro a b ha hb rfl
  rcases first_or_later ha with rfl|a2
  · rcases first_or_later hb with rfl|b2
    · exact lo.ne (sq _)
    · exact hi.not_ge (Nat.mul_le_mul_left _ b2)
  · rw [mul_comm] at hi
    exact hi.not_ge (Nat.mul_le_mul (nonunit_bound hb) a2)

private theorem composite_sum (hk : 1 < k) (hc : Closest k u v) (hp : ¬Nat.Prime (k+1)) :
    u + v < k + 2 := by
  obtain ⟨x,⟨y,eq⟩,hx,lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
  have hy : 2 ≤ y := by
    by_contra! h
    interval_cases y <;> simp at eq
    omega
  have bound := hc.2 x y eq.symm
  nlinarith

private theorem inner_atom (hk : 1 < k) (hu : u < k+1) : Atom k (L k (1+u)) := by
  apply atom_below_square (admissible (by omega) (by omega))
  unfold L
  nlinarith [Nat.mul_lt_mul_of_pos_left hu (show 0 < k by omega)]

private theorem outer_atom (hk : 1 < k) (hu : 0 < u) (hv : 0 < v)
    (sum : u+v < k+2) : Atom k (L k (1+u+v+k)) := by
  apply atom_in_gap (admissible (by omega) (by omega))
  · unfold L
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 1 < u+v by omega) (show 0 < k by omega)]
  · unfold L
    nlinarith [Nat.mul_lt_mul_of_pos_left sum (show 0 < k by omega)]

/-- For each individual first-height pair the atomicity test is identical. -/
theorem pair_atoms_iff (hk : 1 < k) (hc : Closest k u v)
    (hab : (a,b) ∈ fiber k (Real.sqrt (firstSq k u v : ℝ))) :
    Atom k a ∧ Atom k b ↔ ¬Nat.Prime (k+1) := by
  constructor
  · rintro ⟨ha,hb⟩ hp
    have he := (first_least hk hc).unique (first_least hk (prime_closest hp))
    rw [he,first_fiber hk (prime_closest hp)] at hab
    have lo := admissible (show 0 < k by omega) (show 0 < 1 by decide)
    have hi := admissible (show 0 < k by omega) (show 0 < 2 by decide)
    have out : ¬ Atom k (L k (1+1+(k+1)+k)) := fun h =>
      h.2 _ _ lo hi (by unfold L; ring)
    have inn : ¬ Atom k (L k (1+(k+1))) := fun h =>
      h.2 _ _ lo lo (by unfold L; ring)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hab
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact out hb
    · exact out ha
    · exact inn hb
    · exact inn ha
  · intro hp
    have pp : 0 < u*v := by rw [hc.1]; omega
    have pu := Nat.pos_of_mul_pos_right pp
    have pv := Nat.pos_of_mul_pos_left pp
    have bound := composite_sum hk hc hp
    have d : Atom k (L k 1) := by
      apply atom_below_square (admissible (by omega) (by omega))
      unfold L
      nlinarith
    have out := outer_atom hk pu pv bound
    have x := inner_atom hk (show u < k+1 by omega)
    have y := inner_atom hk (show v < k+1 by omega)
    rw [first_fiber hk hc] at hab
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hab
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨d,out⟩
    · exact ⟨out,d⟩
    · exact ⟨x,y⟩
    · exact ⟨y,x⟩

theorem first_atoms_iff (hk : 1 < k) (hc : Closest k u v) :
    (∀ a b : ℕ, (a,b) ∈ fiber k (Real.sqrt (firstSq k u v : ℝ)) →
      Atom k a ∧ Atom k b) ↔ ¬Nat.Prime (k+1) := by
  obtain ⟨a,b,_,_,p,_,_⟩ := shared_at hk hc.1
  exact ⟨fun all => (pair_atoms_iff hk hc p).mp (all a b p),
    fun hp _ _ h => (pair_atoms_iff hk hc h).mpr hp⟩

/-- The first shared height is itself least among atom-only shared heights
exactly for composite least lengths. -/
theorem atom_first_iff (hk : 1 < k) (first : IsLeast {z : ℝ | Shared k z} h) :
    IsLeast {z : ℝ | AtomShared k z} h ↔ ¬Nat.Prime (k+1) := by
  obtain ⟨u,v,hc⟩ := exists_closest k
  obtain rfl := first.unique (first_least hk hc)
  constructor
  · rintro ⟨⟨a,b,_,_,p,_,_,ha,hb,_⟩,_⟩
    exact (pair_atoms_iff hk hc p).mp ⟨ha,hb⟩
  · intro hp
    have all := (first_atoms_iff hk hc).mpr hp
    obtain ⟨a,b,c,d,p,q,gap⟩ := first.1
    refine ⟨⟨a,b,c,d,p,q,gap,(all a b p).1,(all a b p).2,all c d q⟩,?_⟩
    rintro z ⟨x,y,r,s,hx,hr,lt,_⟩
    exact first.2 ⟨x,y,r,s,hx,hr,lt⟩

end TriOctagon.SRGFirstAtoms
