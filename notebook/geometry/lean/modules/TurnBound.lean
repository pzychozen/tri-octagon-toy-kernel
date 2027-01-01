import TwoFamilies
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate

/-! Necessary states for a deterministic reader of an ordered two-letter stream.
The output is consulted only at closure. No transition is required to be
invertible, to be a reflection, or to respect cancellation in the reader. -/
namespace TriOctagon.TurnBound
open TwoFamilies

variable {S : Type*} {s : S} {step : S → Bool → S} {out : S → ℕ}
variable {T R : S → S} {B i p d ℓ : ℕ}

/-- The full promise, using the supplied sector walk, starting at sector zero. -/
def Reads (B : ℕ) (s : S) (step : S → Bool → S) (out : S → ℕ) : Prop :=
  ∀ (w : List Bool) (n : ℤ), walk w 0 = 12*n → n.natAbs ≤ B →
    out (w.foldl step s) = n.natAbs

def pairStep (step : S → Bool → S) (e : Bool) (x : S) := step (step x e) (!e)

/-- The pair starting with M advances two sectors. The pair starting with E
retreats two sectors. -/
def blocks (a b : ℕ) := alternating false (2*a) ++ alternating true (2*b)

theorem block_walk (a b : ℕ) :
    walk (blocks a b) 0 = 2 * ((a:ℤ) - (b:ℤ)) := by
  rw [blocks,walk,List.foldl_append]
  change walk (alternating true (2*b)) (walk (alternating false (2*a)) 0) = _
  rw [straight,straight]
  simp
  omega

theorem pair_iterate (step : S → Bool → S) (e : Bool) (a : ℕ) (x : S) :
    (alternating e (2*a)).foldl step x = (pairStep step e)^[a] x := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+1+1 by omega,alternating,alternating,Bool.not_not]
    simp only [List.foldl_cons,ih,Function.iterate_succ_apply,pairStep]

theorem block_state (step : S → Bool → S) (s : S) (a b : ℕ) :
    (blocks a b).foldl step s = (pairStep step true)^[b] ((pairStep step false)^[a] s) := by
  rw [blocks,List.foldl_append,pair_iterate,pair_iterate]

/-- A smaller test domain for a circle with ℓ pairs per turn. After
i + ℓ d forward pairs the suffix is always the same i + ℓ B reverse pairs. -/
def BlockRule (ℓ B : ℕ) (s : S) (T R : S → S) (out : S → ℕ) : Prop :=
  ∀ i d : ℕ, d ≤ 2*B → out (R^[i+ℓ*B] (T^[i+ℓ*d] s)) = ((d:ℤ)-B).natAbs

theorem blocks_suffice (h : Reads B s step out) :
    BlockRule 6 B s (pairStep step false) (pairStep step true) out := by
  intro i d hbd
  rw [← block_state]
  exact h _ _ (by rw [block_walk]; omega) (by omega)

theorem repeat_multiple (eq : T^[i] s = T^[i+p] s) (h : p ∣ d) :
    T^[i] s = T^[i+d] s := by
  have per : T^[p] (T^[i] s) = T^[i] s := by
    rw [← Function.iterate_add_apply, Nat.add_comm p i, ← eq]
  obtain ⟨a,rfl⟩ := h
  rw [add_comm i,Function.iterate_add_apply,Function.iterate_mul]
  exact (Function.iterate_fixed per a).symm

theorem period_needed (h : BlockRule ℓ B s T R out)
    (eq : T^[i] s = T^[i+p] s) (hd : 0 < d) (mul : p ∣ ℓ*d) :
    2*B ≤ d := by
  by_contra! lt
  have a := h i 0 (by omega)
  rw [Nat.mul_zero,Nat.add_zero,repeat_multiple eq mul,h i d lt.le] at a
  omega

theorem skip (hp : 0 < p) (ℓ : ℕ) :
    0 < p / Nat.gcd p ℓ ∧ p ∣ ℓ * (p / Nat.gcd p ℓ) := by
  have g := Nat.gcd_dvd_left p ℓ
  have id := Nat.mul_div_cancel' g
  constructor
  · by_contra! e
    rw [show p / Nat.gcd p ℓ = 0 from Nat.eq_zero_of_le_zero e,mul_zero] at id
    omega
  · obtain ⟨x,hx⟩ := Nat.gcd_dvd_right p ℓ
    refine ⟨x,?_⟩
    calc
      _ = Nat.gcd p ℓ * x * (p / Nat.gcd p ℓ) := congrArg (· * (p / Nat.gcd p ℓ)) hx
      _ = Nat.gcd p ℓ * (p / Nat.gcd p ℓ) * x := Nat.mul_right_comm _ _ _
      _ = _ := by rw [id]

theorem period_ratio (h : BlockRule ℓ B s T R out) (hp : 0 < p)
    (eq : T^[i] s = T^[i+p] s) : 2*B ≤ p / Nat.gcd p ℓ :=
  period_needed h eq (skip hp ℓ).1 (skip hp ℓ).2

theorem repetition [Fintype S] (s : S) (T : S → S) :
    ∃ i p : ℕ, 0 < p ∧ i+p ≤ Fintype.card S ∧ T^[i] s = T^[i+p] s := by
  let n := Fintype.card S
  let f (a : Fin (n+1)) := T^[a.val] s
  obtain ⟨a,b,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self n)
  have ne' : a.val ≠ b.val := fun h => ne (Fin.ext h)
  have ha : a.val ≤ Fintype.card S := Nat.le_of_lt_succ a.isLt
  have hb : b.val ≤ Fintype.card S := Nat.le_of_lt_succ b.isLt
  rcases lt_or_gt_of_ne ne' with lt|gt
  · exact ⟨a.val,b.val-a.val,by omega,by omega,by rw [Nat.add_sub_of_le lt.le];exact e⟩
  · exact ⟨b.val,a.val-b.val,by omega,by omega,by rw [Nat.add_sub_of_le gt.le];exact e.symm⟩

theorem block_lower [Fintype S] (h : BlockRule ℓ B s T R out) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card S ∧ 2*B ≤ p / Nat.gcd p ℓ := by
  obtain ⟨i,p,hp,b,e⟩ := repetition s T
  exact ⟨p,hp,by omega,period_ratio h hp e⟩

theorem necessary [Fintype S] (h : Reads B s step out) :
    ∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card S ∧ 2*B ≤ p / Nat.gcd p 6 :=
  block_lower (blocks_suffice h)

/-- The arithmetic threshold includes the exceptional radius-one case and
the trivial promise of zero turns. -/
def demand (B : ℕ) : ℕ :=
  if B = 0 then 1 else if B = 1 then 4 else if 3 ∣ 2*B+1 then 2*B+3 else 2*B+1

theorem arithmetic (hp : 0 < p) (hd : 2*B ≤ p / Nat.gcd p 6) : demand B ≤ p := by
  by_cases hg : Nat.gcd p 6 = 1
  · rw [hg,Nat.div_one] at hd
    have odd : ¬ 2 ∣ p := by
      intro even
      have e := Nat.dvd_gcd even (by decide : 2 ∣ 6)
      rw [hg] at e
      omega
    have triple : ¬ 3 ∣ p := by
      intro div
      have e := Nat.dvd_gcd div (by decide : 3 ∣ 6)
      rw [hg] at e
      omega
    unfold demand
    split_ifs <;> omega
  · have pos : 0 < Nat.gcd p 6 := Nat.gcd_pos_of_pos_left _ hp
    have h := Nat.mul_le_mul (show 2 ≤ Nat.gcd p 6 by omega) hd
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p 6)] at h
    unfold demand
    split_ifs <;> omega

theorem lower [Fintype S] (h : Reads B s step out) : demand B ≤ Fintype.card S := by
  obtain ⟨_,hp,le,hd⟩ := necessary h
  exact (arithmetic hp hd).trans le

theorem one_turn [Fintype S] (h : Reads 1 s step out) : 4 ≤ Fintype.card S :=
  lower h

theorem two_turns [Fintype S] (h : Reads 2 s step out) : 5 ≤ Fintype.card S :=
  lower h

theorem four_turns [Fintype S] (h : Reads 4 s step out) : 11 ≤ Fintype.card S :=
  lower h

theorem parity_lower [Fintype S] (h : ∀ (w : List Bool) (n : ℤ), walk w 0 = 12*n →
    out (w.foldl step s) = n.natAbs % 2) : 4 ≤ Fintype.card S := by
  apply one_turn (s:=s) (step:=step) (out:=out)
  intro w n closed bounded
  rw [h w n closed,Nat.mod_eq_of_lt (by omega)]

theorem demand_gt (hB : 2 ≤ B) : 2*B < demand B := by
  unfold demand
  split_ifs <;> omega

theorem demand_coprime (hB : 2 ≤ B) : (demand B).Coprime 6 := by
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right,Nat.coprime_comm,
    Nat.prime_two.coprime_iff_not_dvd,Nat.coprime_comm,Nat.prime_three.coprime_iff_not_dvd]
  unfold demand
  split_ifs <;> omega

theorem demand_feasible (B : ℕ) :
    0 < demand B ∧ 2*B ≤ demand B / Nat.gcd (demand B) 6 := by
  rcases B with _|(_|b)
  · decide
  · decide
  · have h := demand_gt (B:=b+2) (by omega)
    change 0 < demand (b+2) ∧ 2*(b+2) ≤ demand (b+2) / Nat.gcd (demand (b+2)) 6
    rw [(demand_coprime (B:=b+2) (by omega)).gcd_eq_one,Nat.div_one]
    omega

end TriOctagon.TurnBound
