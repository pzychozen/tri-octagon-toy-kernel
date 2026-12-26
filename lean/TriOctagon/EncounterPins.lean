module

public import TriOctagon.ReturnTraffic

/-!
NGI 18 and 21. An entry in the reversal ledger records the *source* end of
the incoming packet. Its opposite is the end at which a local reversal ran.
Only the history through launch, including that update, enters the inverse.
-/
@[expose] public section
namespace TriOctagon.EncounterPins
open ReturnTraffic

def changes (u : Bool) (l : List (Bool × ℕ)) : ℕ :=
  (l.filter fun e => (!e.1) == u).length

def delayed (start : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then start else !start

theorem next_change (b : Bool) (n : ℕ) :
    delayed b (n+1) = delayed (!b) n := by
  unfold delayed
  split <;> split <;> first | omega | simp

/-- Arbitrary prefixes, with no restriction on the meeting calendar. -/
theorem pole_from_count (u : Bool) (l : List (Bool × ℕ)) (p : Bool → Bool) :
    afterMeetings p l u = delayed (p u) (changes u l) := by
  induction l generalizing p with
  | nil => simp [afterMeetings, changes, delayed]
  | cons e es ih =>
    change afterMeetings (reverseAt (!e.1) false p) es u = _
    rw [ih]
    cases u <;> cases h : e.1 <;>
      simp [changes, reverseAt, h, next_change]

theorem parity_only (u : Bool) (l r : List (Bool × ℕ)) (p : Bool → Bool) :
    afterMeetings p l u = afterMeetings p r u ↔
    changes u l % 2 = changes u r % 2 := by
  rw [pole_from_count, pole_from_count]
  cases p u <;> unfold delayed <;> split <;> split <;> simp <;> omega

/-- Nominal 82 degree windows on the segment joining adjacent pin axes.
    Both inequalities include their boundary. -/
theorem overlap (a : ℝ) :
    (a ≤ 82 ∧ 120 - a ≤ 82) ↔ (38 ≤ a ∧ a ≤ 82) := by
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

def readPin (near other : Port) (old now : Bool) : Port :=
  if now = old then other else near

/-- Hypothesis hflip is specific to Exchange with automatic local flips. -/
theorem selected_pin (near other actual : Port) (old now : Bool)
    (candidates : actual = near ∨ actual = other)
    (hflip : now ≠ old ↔ meet (some actual) (some near) = true) :
    readPin near other old now = actual := by
  simp [meet] at hflip
  unfold readPin
  split <;> grind

def send (source : Port) (positive : Bool) :=
  destination ⟨source, signed (-1) positive⟩

def infer (arrival : Port) (positive : Bool) :=
  destination ⟨arrival, -(signed (-1) positive)⟩

theorem correct_sign (g : Port) (b : Bool) : infer (send g b) b = g :=
  inverse_return _ _

theorem sign_identifiable (g : Port) (b observed : Bool) :
    infer (send g b) observed = g ↔ observed = b := by
  rcases g with ⟨u, ⟨j,h⟩⟩
  cases b <;> cases observed <;> simp [infer,send,signed,destination] <;> omega

/-- Recover both the source end and the gap when each local change is read. -/
theorem recover_source (g : Port) (l : List (Bool × ℕ)) (p : Bool → Bool) :
    let a := send g (afterMeetings p l g.upper)
    infer a (delayed (p (!a.upper)) (changes (!a.upper) l)) = g := by
  have opposite : ∀ b, (!(send g b).upper) = g.upper := by simp [send, destination]
  dsimp only
  rw [opposite, ← pole_from_count, correct_sign]

/-- Replacing the launch sign by another history succeeds exactly when
    the corresponding end has equal reversal parity. -/
theorem current_iff (g : Port) (l r : List (Bool × ℕ)) (p : Bool → Bool) :
    infer (send g (afterMeetings p l g.upper)) (afterMeetings p r g.upper) = g ↔
    changes g.upper r % 2 = changes g.upper l % 2 := by
  rw [sign_identifiable, parity_only]

/-- The shared arrival upper A can meet a new departure there or miss a
    departure from upper C. Both subsequent packets reach lower B. -/
theorem same_letters :
    send ⟨false,1⟩ true = ⟨true,0⟩ ∧
    send ⟨true,0⟩ false = ⟨false,1⟩ ∧
    send ⟨true,2⟩ true = ⟨false,1⟩ ∧
    (⟨true,0⟩ : Port) ≠ ⟨true,2⟩ := by decide

end TriOctagon.EncounterPins
