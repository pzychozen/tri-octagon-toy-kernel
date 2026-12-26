module

public import TriOctagon.EncounterPins

/-!
NGI 22. The lower pin b at tick s sends with sign l. At tick s + 15
the upper pin j processes the encounter, then departs with its updated
sign. The lower end hears d at s + 30. Both flights must exist.
-/
@[expose] public section
namespace TriOctagon.Recovery
open ReturnTraffic EncounterPins

def turn (p changed : Bool) : Bool := if changed then !p else p

def hit (b j : Fin 3) (l : Bool) : Bool :=
  meet (some (send ⟨false,b⟩ l)) (some ⟨true,j⟩)

def down (j : Fin 3) (p : Bool) : Fin 3 := (send ⟨true,j⟩ p).gap

def heard (b j : Fin 3) (l q : Bool) : Fin 3 := down j (turn q (hit b j l))

def signAt (j d : Fin 3) : Bool := decide ((infer ⟨false,d⟩ true).gap = j)

theorem skips_source : ∀ (j : Fin 3) (p : Bool), down j p ≠ j := by decide

theorem read_sign : ∀ (j : Fin 3) (p : Bool), signAt j (down j p) = p := by decide

theorem same_pin : ∀ (b j : Fin 3) (l q : Bool), heard b j l q = b → l = q := by
  decide

/-- A repeated lower pin forces the sign relation, yet two upper
    departures differing in both pin and reversal bit can realize it. -/
theorem same_pin_ambiguous : ∀ (b : Fin 3) (l : Bool),
    ∃ j k : Fin 3, j ≠ k ∧ hit b j l = true ∧ hit b k l = false ∧
      heard b j l l = b ∧ heard b k l l = b := by decide

/-- Exact criterion for ambiguity of the upper pre-sign with a known
    lower launch sign, before applying any packet or history constraints. -/
theorem ambiguous_iff_target : ∀ (b d : Fin 3) (l : Bool),
    ((∃ j : Fin 3, heard b j l true = d) ∧ (∃ k : Fin 3, heard b k l false = d)) ↔
    d = (send ⟨false,b⟩ l).gap := by decide

theorem hit_cannot_echo_target : ∀ (b j : Fin 3) (l q : Bool),
    heard b j l q = (send ⟨false,b⟩ l).gap → hit b j l = false := by decide

/-- Exactly one reversal opportunity between two recovered signs. -/
theorem one_opportunity (j k : Fin 3) (p f : Bool) :
    decide (signAt j (down j p) ≠ signAt k (down k (turn p f))) = f := by
  rw [read_sign, read_sign]
  cases p <;> cases f <;> decide

/-- The second opportunity is observed. This recovers a missing first
    bit before it, even if the signs at both endpoints are equal. -/
theorem one_missing (j k : Fin 3) (p hidden known : Bool) :
    decide (signAt j (down j p) ≠
      turn (signAt k (down k (turn (turn p hidden) known))) known) = hidden := by
  rw [read_sign, read_sign]
  cases p <;> cases hidden <;> cases known <;> decide

theorem two_missing (p a b : Bool) :
    turn (turn p a) b = turn (turn p (!a)) (!b) := by
  cases p <;> cases a <;> cases b <;> decide

/-- Seven later lower opportunities, even at a 15-tick deadline. -/
theorem latest_lower (n : ℕ) : 2 * n ≤ 15 ↔ n ≤ 7 := by omega

theorem wrong_end (s : ℕ) :
    (s+15) % 2 ≠ s % 2 ∧ (s+14) % 2 = s % 2 ∧ (s+16) % 2 = s % 2 := by
  omega

end TriOctagon.Recovery
