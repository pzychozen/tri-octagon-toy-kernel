import Std
/-!
The two families on a lifted twelve-sector circle.
false = mean (M), true = equality (E). Sector k is above boundary k.
The upper boundary of an even sector is M. A transverse crossing moves
one sector in the direction prescribed by its label. Angular geometry,
transversality and the promised winding bound are premises external to Lean.
-/
namespace TwoFamilies

def hop (k : Int) (e : Bool) : Int :=
  if (decide (k % 2 = 1)) = e then k+1 else k-1

def walk (w : List Bool) (k : Int) : Int := w.foldl hop k

theorem cancel (k : Int) (e : Bool) : hop (hop k e) e = k := by
  cases e <;> simp [hop] <;> (repeat' split) <;> omega

theorem mirror (k : Int) (e : Bool) : hop (-1-k) e = -1-hop k e := by
  cases e <;> simp [hop] <;> (repeat' split) <;> omega

theorem opposite_start (w : List Bool) (k : Int) : walk w (-1-k) = -1-walk w k := by
  induction w generalizing k with
  | nil => simp [walk]
  | cons e w ih =>
    change walk w (hop (-1-k) e) = -1-walk w (hop k e)
    rw [mirror,ih]

/-- The two starting parities can be represented by sectors zero and minus one. -/
theorem unsigned (w : List Bool) (k : Int) (start : k = 0 ∨ k = -1) :
    (walk w k - k).natAbs = (walk w 0).natAbs := by
  have h := opposite_start w 0
  rcases start with rfl | rfl <;> simp at * <;> omega

theorem erase_same (p r : List Bool) (k : Int) (e : Bool) :
    walk (p ++ e :: e :: r) k = walk (p ++ r) k := by
  simp [walk,List.foldl_append,cancel]

/-- An alternating remainder traverses one sector at each step.
    The next required letter across the upper boundary toggles at every step. -/
def alternating (e : Bool) : Nat → List Bool
  | 0 => []
  | n+1 => e :: alternating (!e) n

theorem straight (n : Nat) (k : Int) (e : Bool) :
    walk (alternating e n) k =
    if decide (k % 2 = 1) = e then k + (n : Int) else k - (n : Int) := by
  induction n generalizing k e with
  | zero => simp [alternating,walk]
  | succ n ih =>
    change walk (alternating (!e) n) (hop k e) = _
    rw [ih]
    cases e <;> simp [hop] <;> (repeat' split) <;> omega

theorem survives (w : List Bool) (e : Bool) (n : Nat) (turns : Int)
    (preserved : walk w 0 = walk (alternating e n) 0)
    (closed : walk w 0 = 12*turns) :
    n = 12*turns.natAbs := by
  rw [straight,closed] at preserved
  split at preserved <;> omega

def step2 (s : Bool × Bool) (e : Bool) : Bool × Bool :=
  if e then (s.1, s.2 ^^ s.1) else (!s.1, s.2)

def code2 (k : Int) : Bool × Bool :=
  (decide (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 5 ∨ k % 8 = 6),
   decide (2 ≤ k % 8 ∧ k % 8 ≤ 5))

theorem step2_ok (k : Int) (e : Bool) : step2 (code2 k) e = code2 (hop k e) := by
  have cases8 : k % 8 = 0 ∨ k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨
      k % 8 = 4 ∨ k % 8 = 5 ∨ k % 8 = 6 ∨ k % 8 = 7 := by omega
  rcases cases8 with h|h|h|h|h|h|h|h <;> cases e <;>
    first | (have he : k % 2 = 0 := by omega
             have hp : (k+1)%8 = (k%8+1)%8 := by omega
             have hm : (k-1)%8 = (k%8-1)%8 := by omega
             simp [hop,he,code2,step2,hp,hm,h] <;> decide)
          | (have he : k % 2 = 1 := by omega
             have hp : (k+1)%8 = (k%8+1)%8 := by omega
             have hm : (k-1)%8 = (k%8-1)%8 := by omega
             simp [hop,he,code2,step2,hp,hm,h] <;> decide)

theorem track2 (w : List Bool) (k : Int) : w.foldl step2 (code2 k) = code2 (walk w k) := by
  induction w generalizing k with
  | nil => rfl
  | cons e w ih =>
    change w.foldl step2 (step2 (code2 k) e) = code2 (walk w (hop k e))
    rw [step2_ok,ih]

theorem parity (w : List Bool) (n : Int) (closed : walk w 0 = 12*n) :
    w.foldl step2 (false,false) = (false,decide (n % 2 = 1)) := by
  change w.foldl step2 (code2 0) = _
  rw [track2,closed]
  by_cases h : n%2 = 0
  · have e : 12*n%8=0 := by omega
    simp [code2,e,h]
  · have e : 12*n%8=4 := by omega
    have u : n%2=1 := by omega
    simp [code2,e,u]

def mod5 (x : Int) : Fin 5 := ⟨(x%5).toNat,by omega⟩

def step5 (s : Fin 5) (e : Bool) : Fin 5 :=
  mod5 ((if e then 1 else 0) - (s.val : Int))

def code5 (k : Int) : Fin 5 :=
  mod5 (if k%2 = 0 then k/2 else -(k/2))

theorem step5_ok (k : Int) (e : Bool) : step5 (code5 k) e = code5 (hop k e) := by
  apply Fin.ext
  cases e <;> simp [step5,code5,hop,mod5] <;> (repeat' split) <;> omega

theorem track5 (w : List Bool) (k : Int) : w.foldl step5 (code5 k) = code5 (walk w k) := by
  induction w generalizing k with
  | nil => rfl
  | cons e w ih =>
    change w.foldl step5 (step5 (code5 k) e) = code5 (walk w (hop k e))
    rw [step5_ok,ih]

theorem closed5 (w : List Bool) (n : Int) (closed : walk w 0 = 12*n) :
    w.foldl step5 0 = mod5 n := by
  change w.foldl step5 (code5 0) = _
  rw [track5,closed]
  apply Fin.ext
  have h : 12*n%2 = 0 := by omega
  simp only [code5,mod5,h,ite_true]
  omega

def answer5 (s : Fin 5) := min s.val (5-s.val)

theorem exact5 (w : List Bool) (n : Int) (closed : walk w 0 = 12*n)
    (bounded : -2 ≤ n ∧ n ≤ 2) :
    answer5 (w.foldl step5 0) = n.natAbs := by
  rw [closed5 w n closed]
  unfold answer5 mod5
  simp only
  omega

/-- Repeating one ME pair six times gives one full turn. For any finite
machine separating 0, 1 and 2 turns, its first five pair-prefix states
have to be pairwise distinct. No bound on other inputs is needed. -/
theorem five_distinct {S : Type} (s : S) (T : S → S) (out : S → Nat)
    (zero : out s = 0)
    (one : out (T (T (T (T (T (T s)))))) = 1)
    (two : out (T (T (T (T (T (T (T (T (T (T (T (T s)))))))))))) = 2) :
    s ≠ T s ∧ s ≠ T (T s) ∧ s ≠ T (T (T s)) ∧ s ≠ T (T (T (T s))) ∧
    T s ≠ T (T s) ∧ T s ≠ T (T (T s)) ∧ T s ≠ T (T (T (T s))) ∧
    T (T s) ≠ T (T (T s)) ∧ T (T s) ≠ T (T (T (T s))) ∧
    T (T (T s)) ≠ T (T (T (T s))) := by
  grind

theorem witnesses :
    let t : List Bool := [false,true,false,true,false,true,false,true,false,true,false,true]
    walk [] 0 = 0 ∧ walk t 0 = 12 ∧ walk (t ++ t) 0 = 24 := by decide

set_option maxRecDepth 8192 in
theorem three_turn_alias :
    let t := alternating false 12
    answer5 ((t++t++t).foldl step5 0) = answer5 ((t++t).foldl step5 0) ∧
    ((t++t++t).foldl step2 (false,false)).2 ≠ ((t++t).foldl step2 (false,false)).2 := by
  decide

#print axioms cancel
#print axioms mirror
#print axioms opposite_start
#print axioms erase_same
#print axioms straight
#print axioms survives
#print axioms step2_ok
#print axioms track2
#print axioms step5_ok
#print axioms track5
#print axioms closed5
#print axioms three_turn_alias
#print axioms unsigned
#print axioms parity
#print axioms exact5
#print axioms five_distinct
#print axioms witnesses
end TwoFamilies
