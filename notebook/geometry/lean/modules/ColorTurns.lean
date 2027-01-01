import CancelTurns
import Mathlib.Tactic.Ring

/-! Binary recolorings of the six unoriented side lines.
The boundary from sector k to k+1 has index k mod 6. -/
namespace TriOctagon.ColorTurns
open TriOctagon.CancelTurns TwoFamilies

abbrev Paint := ℕ → Bool
def color (f : Paint) (k : ℤ) := f (k%6).toNat
def val (e : Bool) : ℤ := if e then -1 else 1
def signed (k x : ℤ) := if k%2 = 0 then x else -x
def partialSum (f : Paint) : ℕ → ℤ
  | 0 => 0
  | n+1 => partialSum f n + signed n (val (f n))
def jump (f : Paint) := partialSum f 6
def potential (f : Paint) (k : ℤ) := (k/6)*jump f + partialSum f (k%6).toNat

theorem inc (f : Paint) (k : ℤ) :
    potential f (k+1) - potential f k = signed k (val (color f k)) := by
  unfold potential color
  by_cases h : k%6=5
  · have a : (k+1)/6=k/6+1 := by omega
    have b : (k+1)%6=0 := by omega
    have c : k%2=1 := by omega
    rw [a,b,h,add_mul,one_mul,jump]
    change _ + partialSum f 0 - (_ + partialSum f 5) = _
    rw [partialSum,show partialSum f 6 = partialSum f 5 + signed 5 (val (f 5)) from rfl]
    simp [signed,c]
  · have a : (k+1)/6=k/6 := by omega
    have b : ((k+1)%6).toNat=(k%6).toNat+1 := by omega
    have c : ((k%6).toNat:ℤ)%2=k%2 := by omega
    rw [a,b,partialSum,signed,signed,c]
    ring

theorem lap (f : Paint) (k w : ℤ) :
    potential f (k+12*w) - potential f k = 2*w*jump f := by
  have a : (k+12*w)/6=k/6+2*w := by omega
  have b : (k+12*w)%6=k%6 := by omega
  unfold potential
  rw [a,b]
  ring

def finish (k : ℤ) : List Bool → ℤ
  | [] => k
  | d::t => finish (if d then k+1 else k-1) t

def feed (f : Paint) (k : ℤ) : List Bool → List Bool
  | [] => []
  | d::t => color f (if d then k else k-1) :: feed f (if d then k+1 else k-1) t

theorem integral (f : Paint) (k : ℤ) (t : List Bool) :
    signed k (contrast (feed f k t)) = potential f (finish k t) - potential f k := by
  induction t generalizing k with
  | nil => simp [feed,finish,contrast,signed]
  | cons d t ih =>
    cases d
    · have a := inc f (k-1)
      rw [sub_add_cancel] at a
      have b := ih (k-1)
      simp only [feed,finish,contrast,Bool.false_eq_true,ite_false]
      unfold signed val at *
      split at a <;> split at b <;> split <;> omega
    · have a := inc f k
      have b := ih (k+1)
      simp only [feed,finish,contrast,ite_true]
      unfold signed val at *
      split at a <;> split at b <;> split <;> omega

theorem residual (f : Paint) (k w : ℤ) (t r : List Bool)
    (cl : finish k t = k+12*w) (red : Reduces (feed f k t) r) (stop : Stuck r) :
    r.length = (2*w*jump f).natAbs := by
  have e := integral f k t
  rw [cl,lap] at e
  rw [identified red stop,normal,alt_length,displacement]
  simp only [Int.zero_emod,ite_true,zero_add]
  rw [← e]
  unfold signed
  split <;> simp

def palette (a b c d e f : Bool) (i : ℕ) :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

theorem maximizing : ∀ a b c d e f : Bool,
    (jump (palette a b c d e f)).natAbs = 6 ↔
    (a=c ∧ c=e ∧ b=d ∧ d=f ∧ a≠b) := by decide

theorem spectrum : ∀ a b c d e f : Bool,
    let n := (jump (palette a b c d e f)).natAbs
    n=0 ∨ n=2 ∨ n=4 ∨ n=6 := by decide

/-- At zero gain some cyclic shift is a palindrome. A half-turn
followed by its reverse then has the same colors as a full turn. -/
theorem invisible : ∀ a b c d e f : Bool,
    jump (palette a b c d e f) = 0 ↔
    (a=f ∧ b=e ∧ c=d) ∨ (b=a ∧ c=f ∧ d=e) ∨ (c=b ∧ d=a ∧ e=f) := by decide

theorem canonical (k w : ℤ) (t r : List Bool)
    (cl : finish k t = k+12*w)
    (red : Reduces (feed (palette false true false true false true) k t) r)
    (stop : Stuck r) :
    r.length = 12*w.natAbs := by
  rw [residual _ _ _ _ _ cl red stop,
    show jump (palette false true false true false true) = 6 by decide]
  omega

end TriOctagon.ColorTurns
