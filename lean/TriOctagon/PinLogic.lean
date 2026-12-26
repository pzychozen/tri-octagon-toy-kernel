module

public import Std

@[expose] public section
namespace TriOctagon.NGI25

abbrev Delay := Fin 3
def flight (d : Delay) : Nat := 18 + d.val

def allowed (openAt : Nat → Prop) (d : Delay) (t : Nat) : Prop :=
  2 * flight d ≤ t ∧ openAt (t - 2 * flight d)

def keep (openAt : Nat → Prop) (d : Delay) : List Nat → Prop
  | [] => True
  | t :: ts => allowed openAt d t ∧ keep openAt d ts

theorem memory (openAt : Nat → Prop) (d : Delay) (ts : List Nat) :
    keep openAt d ts ↔ ∀ t ∈ ts, allowed openAt d t := by
  induction ts with
  | nil => simp [keep]
  | cons t ts ih => simp [keep, ih]

theorem reply_pin_survives (openAt : Nat → Prop) (d : Delay) (ts : List Nat)
    (reply : ∀ t ∈ ts, ∃ s, openAt s ∧ t = s + 2 * flight d) :
    keep openAt d ts := by
  apply (memory openAt d ts).mpr
  intro t h
  obtain ⟨s, hs, ht⟩ := reply t h
  unfold allowed
  exact ⟨by omega, by rwa [show t - 2 * flight d = s by omega]⟩

theorem pin_is_sticky (openAt : Nat → Prop) (d : Delay) (ts : List Nat)
    (t : Nat) (h : ¬keep openAt d ts) : ¬keep openAt d (t :: ts) :=
  fun k => h k.2

theorem two_contacts (o : Nat → Prop)
    (first : ¬o 425) (second : ¬o 721 ∧ ¬o 717) :
    ¬∃ d, keep o d [757,463] := by
  rintro ⟨⟨d,hd⟩,k⟩
  have cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact second.1 k.1.2
  · exact first k.2.1.2
  · exact second.2 k.1.2

theorem changing_delay_counterexample :
    (∀ t ∈ [757,463], ∃ d, allowed (fun s => s = 427 ∨ s = 719) d t)
    ∧ ¬∃ d, keep (fun s => s = 427 ∨ s = 719) d [757,463] := by
  refine ⟨?_, two_contacts _ (by decide) (by decide)⟩
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ⟨1, by simp [allowed,flight]⟩
  · exact ⟨0, by simp [allowed,flight]⟩

def gap (a b : Nat) : Nat := (a + 2*b) % 3

theorem counter_ticks (a b k : Nat) :
    gap ((a + k) % 12) ((b + k) % 12) = gap a b := by
  unfold gap
  omega

theorem write_difference (a b : Nat) :
    gap ((a + 4) % 12) b = (gap a b + 1) % 3 := by
  unfold gap
  omega

-- Twice the signed 1:2:3 vector with the horizontal sqrt 3 factored out.
def s (m : Fin 8) (i : Nat) : Int := if m.val / 2^i % 2 = 0 then -1 else 1
def x (m : Fin 8) : Int := -2*s m 1 + 3*s m 2
def y (m : Fin 8) : Int := 2*s m 0 - 2*s m 1 - 3*s m 2

theorem no_zero_vector : ∀ m, x m ≠ 0 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem eight_directions : ∀ a b, x a * y b = x b * y a →
    0 < 3*x a*x b + y a*y b → a = b := by decide

end TriOctagon.NGI25
