import TurnBound
import Mathlib.Data.Fintype.Card

/-! Twelve of the sixteen four-block words already force five letter states.
At depth three consider the pair of outputs after H and F respectively.
The four signatures (2,1), (1,0), (0,1), (1,2) would exhaust four states.
For each remaining assignment the action of one block has a four-cycle,
while the other block has a point fixed by its square. The two identities
M ∘ F = H ∘ M and E ∘ H = F ∘ E exclude this. -/
namespace TriOctagon.FixedWords
variable {S : Type*}

def cube (M E : S → S) (s : S) := E (M (E (M (E (M s)))))

theorem impossible (F H M E : S → S) (a b c A B C D : S) (out : S → ℕ)
    (cf : ∀ x, M (F x) = H (M x)) (ch : ∀ x, E (H x) = F (E x))
    (all : ∀ x : S, x=A ∨ x=B ∨ x=C ∨ x=D)
    (aa : H a = A) (ab : F a = B) (ba : H b = B) (bb : F b = C)
    (ca : H c = C) (cb : F c = D)
    (ha : out (H A) = 2) (fa : out (F A) = 1)
    (hb : out (H B) = 1) (fb : out (F B) = 0)
    (hc : out (H C) = 0) (fc : out (F C) = 1)
    (hd : out (H D) = 1) (fd : out (F D) = 2) : False := by
  -- Possible assignments to the three two-block prefix states.
  have ha' := all a
  have hb' := all b
  have hc' := all c
  have key : (a=A ∧ b=B ∧ c=C) ∨ (a=B ∧ b=C ∧ c=D) ∨
      (a=C ∧ b=D ∧ c=A) ∨ (a=D ∧ b=A ∧ c=B) := by
    clear all cf ch
    grind
  rcases key with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · have fix := ch a
    have last := all (F D)
    have e := all (E a)
    clear all cf ch
    grind
  · have fix := cf a
    have last := all (H A)
    have e := all (M a)
    clear all cf ch
    grind
  · have fix : F (F (E a)) = E a := by rw [← ch,← ch,aa,ca]
    have last := all (F B)
    have e := all (E a)
    clear all cf ch
    grind
  · have fix : H (H (M a)) = M a := by rw [← cf,← cf,ab,cb]
    have last := all (H C)
    have e := all (M a)
    clear all cf ch
    grind
def half (b : Bool) : List Bool :=
  if b then [false,true,false,true,false,true] else [true,false,true,false,true,false]

def word (a b c d : Bool) := half a ++ half b ++ half c ++ half d

def Exact (s : S) (step : S → Bool → S) (out : S → ℕ) : Prop :=
  ∀ (a b c d : Bool) (n : ℤ), TwoFamilies.walk (word a b c d) 0 = 12*n →
    out ((word a b c d).foldl step s) = n.natAbs

theorem five [Fintype S] {s : S} {step : S → Bool → S} {out : S → ℕ}
    (ok : Exact s step out) : 5 ≤ Fintype.card S := by
  by_contra! lt
  let M (x : S) := step x false
  let E (x : S) := step x true
  let F := cube M E
  let H := cube E M

  let a := H (H s)
  let b := F (H s)
  let c := F (F s)
  let A := H a
  let B := F a
  let C := F b
  let D := F c
  have ha : out (H A) = 2 := (ok false false false false (-2) (by decide)).trans (by decide)
  have fa : out (F A) = 1 := (ok false false false true (-1) (by decide)).trans (by decide)
  have hb : out (H B) = 1 := (ok false false true false (-1) (by decide)).trans (by decide)
  have fb : out (F B) = 0 := ok false false true true 0 (by decide)
  have hc : out (H C) = 0 := ok false true true false 0 (by decide)
  have fc : out (F C) = 1 := ok false true true true 1 (by decide)
  have hd : out (H D) = 1 := ok true true true false 1 (by decide)
  have fd : out (F D) = 2 := ok true true true true 2 (by decide)
  classical
  have all (x : S) : x=A ∨ x=B ∨ x=C ∨ x=D := by
    by_contra! ne
    have card : ({x,A,B,C,D} : Finset S).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp; grind),
        Finset.card_insert_of_notMem (by simp; grind),Finset.card_insert_of_notMem (by simp; grind),
        Finset.card_insert_of_notMem (by simp; grind),Finset.card_singleton]
    exact (not_le.mpr lt) (card ▸ Finset.card_le_univ _)
  have ba : H b = B := by
    have h : out (H (H b)) = 1 := (ok false true false false (-1) (by decide)).trans (by decide)
    have f : out (F (H b)) = 0 := ok false true false true 0 (by decide)
    have e := all (H b)
    clear all
    grind
  have ca : H c = C := by
    have h : out (H (H c)) = 0 := ok true true false false 0 (by decide)
    have f : out (F (H c)) = 1 := ok true true false true 1 (by decide)
    have e := all (H c)
    clear all
    grind
  exact impossible F H M E a b c A B C D out (fun _ => rfl) (fun _ => rfl)
    all rfl rfl ba rfl ca rfl ha fa hb fb hc fc hd fd

theorem length_24 (a b c d : Bool) : (word a b c d).length = 24 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem fixed_lower [Fintype S] {s : S} {step : S → Bool → S} {out : S → ℕ}
    (ok : ∀ (w : List Bool) (n : ℤ), w.length = 24 → TwoFamilies.walk w 0 = 12*n →
      out (w.foldl step s) = n.natAbs) : 5 ≤ Fintype.card S :=
  five (s:=s) (step:=step) (out:=out)
    (fun a b c d n h => ok _ n (length_24 a b c d) h)

end TriOctagon.FixedWords
