import Lean
/- Counts are in twelfths of a turn. Positive n follows the same fixed clock.
   Measure the first phase relative to the second from a common zero. -/
set_option autoImplicit false
namespace Forward11
def co (n : Nat) := (4*n - 3*n) % 12
def counter (n : Nat) := (4*n + 3*n) % 12

theorem same_step (n : Nat) : co n = n % 12 := by
  unfold co
  omega

theorem simultaneous_predecessor (n : Nat) :
    (n % 3 = 2 ∧ n % 4 = 3) ↔ n % 12 = 11 := by
  omega

theorem first (n : Nat) (h : n % 3 = 2 ∧ n % 4 = 3) : 11 ≤ n := by
  have := (simultaneous_predecessor n).mp h
  omega

theorem both_close (n : Nat) :
    (co n = 0 ↔ n % 12 = 0) ∧ (counter n = 0 ↔ n % 12 = 0) := by
  unfold co counter
  omega

theorem negative_mark (n : Nat) :
    (co n = 11 ↔ n % 12 = 11) ∧ (counter n = 11 ↔ n % 12 = 5) := by
  unfold co counter
  omega

theorem at_eleven :
    11 % 3 = 2 ∧ 11 % 4 = 3 ∧ co 11 = 11 ∧ counter 11 = 5 := by decide
end Forward11
