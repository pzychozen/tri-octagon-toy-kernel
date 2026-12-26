module

public import Std

@[expose] public section
namespace TriOctagon.NGI26

-- A mark is an exclusion bit. True means excluded.
abbrev Pins := Bool × Bool × Bool
abbrev Code := Fin 3 × Fin 3 × Fin 3

def digit (a : Bool) : Fin 3 := if a then 1 else 0

def encode (m : Pins) (negative : Bool) : Code :=
  let (a,b,c) := m
  if !negative then (digit a, digit b, digit c)
  else if a = b then (2, digit b, digit c)
  else (digit a, 2, digit c)

def decode (r : Code) : Option (Pins × Bool) :=
  let (a,b,c) := r
  if c = 2 ∨ (a = 2 ∧ b = 2) then none
  else if a = 2 then some ((b = 1, b = 1, c = 1), true)
  else if b = 2 then some ((a = 1, a = 0, c = 1), true)
  else some ((a = 1, b = 1, c = 1), false)

theorem read_after_write : ∀ (a b c sign : Bool),
    decode (encode (a,b,c) sign) = some ((a,b,c),sign) := by decide

theorem unique_sign_word (m n : Pins) (s t : Bool) (h : encode m s = encode n t) :
    m = n ∧ s = t := by
  have d := congrArg decode h
  rcases m with ⟨a,b,c⟩
  rcases n with ⟨a',b',c'⟩
  rw [read_after_write,read_after_write] at d
  exact Prod.mk.inj (Option.some.inj d)

def oneWrite (u v : Code) : Prop :=
  u.2.2 = v.2.2 ∧ ((u.1 ≠ v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ u.2.1 ≠ v.2.1))

instance (u v : Code) : Decidable (oneWrite u v) := by
  unfold oneWrite
  infer_instance

theorem flip_one_counter : ∀ a b c s, oneWrite (encode (a,b,c) s) (encode (a,b,c) (!s)) := by decide

-- The same observed flip applied to both branches preserves their disagreement.
theorem common_observation : ∀ (p q hit : Bool),
    ((p ^^ hit) ^^ (q ^^ hit)) = (p ^^ q) := by decide

theorem identical_recording (p q : Bool) (hits : List Bool) :
    ((hits.foldl Bool.xor p) ^^ (hits.foldl Bool.xor q)) = (p ^^ q) := by
  induction hits generalizing p q with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact (ih _ _).trans (common_observation p q d)

-- A group writer can reach either alternative trit while retaining the
-- original counter modulo four and advancing the chosen difference by d.
theorem counter_write (a b d : Nat) :
    ((a + 4*d) % 12) % 4 = a % 4 ∧
    ((a + 4*d) % 12 + 2*b) % 3 = (a + 2*b + d) % 3 := by omega

end TriOctagon.NGI26
