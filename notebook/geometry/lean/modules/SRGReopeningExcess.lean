module

public import SRGReopeningFamily

/-!
# Holding the excess of a factor sum fixed

At a square step n² write u+v = 2n+p. Once p ≥ 3 a divisor of p²−4
determines the quotient and the step. This bounds the search without a
cutoff on n. We include exact classification through p = 10.
-/

@[expose] public section
namespace TriOctagon.SRGReopeningExcess

open TriOctagon.SRGClosest TriOctagon.SRGTransition TriOctagon.SRGReopening
open TriOctagon.SRGReopeningFamily TriOctagon.SRGReopeningPairs

theorem fixed_excess {n u v b p : ℕ} (huv : u < v) (hb : 1 < b) (hp : 3 ≤ p)
    (f : u*v = n^2+1) (s : u+v = 2*n+p) (q : n^2 = b^2*(v-u)) :
    ∃ a : ℕ, 0 < a ∧ v-u = a^2 ∧ n = b*a ∧
      a ∣ p^2-4 ∧ a ≤ p^2-4 ∧ 4*p*a*b = a^4+4-p^2 := by
  obtain ⟨a,ha,hn⟩ := split_root hb q
  have h : u+a^2 = v := by omega
  have apos : 0 < a := by
    by_contra! z
    rw [show a=0 by omega] at h
    norm_num at h
    omega
  have e : 4*p*a*b+p^2 = a^4+4 := by
    rw [hn] at f s
    nlinarith only [f,congrArg (fun z : ℕ => z^2) s,
      congrArg (fun z : ℕ => z^2) h,congrArg (fun z : ℕ => z*u) h]
  have big : 4 < p^2 := by nlinarith
  have div : a ∣ p^2-4 := by
    rw [show p^2-4 = a^4-4*p*a*b by omega]
    exact Nat.dvd_sub (dvd_pow_self a (by decide : 4 ≠ 0))
      (dvd_mul_of_dvd_left (dvd_mul_left a (4*p)) b)
  exact ⟨a,apos,ha,hn,div,Nat.le_of_dvd (by omega) div,by omega⟩

/- A complete candidate test on excess and the square root of the difference. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem excess_table : ∀ i : Fin 11, ∀ j : Fin 97,
    let p := i.val
    let a := j.val
    3 ≤ p → 0 < a → (p^2-4)%a = 0 →
    (a^4+4-p^2)%(4*p*a) = 0 → 4*p*a < a^4+4-p^2 →
    (p=5 ∧ (a=7 ∨ a=21)) ∨ (p=10 ∧ (a=6 ∨ a=12)) := by decide +kernel

theorem bounded_excess {n u v b p : ℕ} (huv : u < v) (hb : 1 < b)
    (hp : 3 ≤ p) (lim : p ≤ 10)
    (f : u*v = n^2+1) (s : u+v = 2*n+p) (q : n^2 = b^2*(v-u)) :
    (p=5 ∧ (n=119 ∨ n=9723)) ∨ (p=10 ∧ (n=30 ∨ n=516)) := by
  obtain ⟨a,apos,_,hn,div,small,eq⟩ := fixed_excess huv hb hp f s q
  have h : p^2 ≤ 100 := by nlinarith
  have g := excess_table ⟨p,by omega⟩ ⟨a,by omega⟩
  dsimp only at g
  have prod : 0 < 4*p*a := by positivity
  have big := Nat.mul_lt_mul_of_pos_left hb prod
  rw [Nat.mul_one] at big
  have pair := g hp apos (Nat.mod_eq_zero_of_dvd div)
    (Nat.mod_eq_zero_of_dvd ⟨b,eq.symm⟩) (by omega)
  rcases pair with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> norm_num at eq <;> omega

/-- To certify a closest pair, only test divisors strictly above u and at most n. -/
theorem no_closer (n u v : ℕ) (f : u*v = n^2+1) (lt : u < v)
    (tab : ∀ j : Fin (n-u), (n^2+1)%(u+1+j.val) ≠ 0) :
    Closest (n^2) u v := by
  have cut (x y : ℕ) (e : x*y = n^2+1) (le : x ≤ y) : u+v ≤ x+y := by
    have pos : 0 < x := by
      by_contra! z
      rw [show x=0 by omega,Nat.zero_mul] at e
      omega
    have un : 0 < u := by
      by_contra! z
      rw [show u=0 by omega,Nat.zero_mul] at f
      omega
    have nv : 0 < n := by
      have z := Nat.mul_lt_mul_of_pos_left lt un
      have z' := Nat.le_mul_self u
      nlinarith
    have lim : x ≤ n := by
      by_contra! bad
      have h := Nat.mul_self_le_mul_self (show n+1 ≤ x by omega)
      have hh := Nat.mul_le_mul_left x le
      nlinarith
    by_cases low : x ≤ u
    · apply Nat.le_of_mul_le_mul_left _ pos
      have nonneg := mul_nonneg (show (0:ℤ) ≤ (u:ℤ)-x by omega)
        (show (0:ℤ) ≤ (v:ℤ)-x by omega)
      nlinarith only [f,e,nonneg]
    · have z := tab ⟨x-(u+1),by omega⟩
      dsimp only at z
      rw [show u+1+(x-(u+1))=x by omega] at z
      exact False.elim (z (Nat.mod_eq_zero_of_dvd ⟨y,e.symm⟩))
  refine ⟨f,?_⟩
  intro x y e
  rcases le_total x y with h | h
  · exact cut x y e h
  · rw [Nat.add_comm x y]
    exact cut y x (by rw [Nat.mul_comm]; exact e) h

/-- The excess of the minimizing sum must be specified at the same pair
as the square quotient. -/
def realizes (n p : ℕ) : Prop :=
  ∃ u v b : ℕ, Closest (n^2) u v ∧ u < v ∧ 1 < b ∧
    u+v = 2*n+p ∧ n^2 = b^2*(v-u)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem others : realizes 119 5 ∧ realizes 9723 5 ∧ realizes 516 10 := by
  refine ⟨⟨97,146,17,?_,by decide,by decide,by decide,by decide⟩,
          ⟨9505,9946,463,?_,by decide,by decide,by decide,by decide⟩,
          ⟨449,593,43,?_,by decide,by decide,by decide,by decide⟩⟩
  all_goals apply no_closer <;> decide +kernel

/-- All positive excesses through ten. There is no bound on n. -/
theorem through_ten (n p : ℕ) (hn : 2 ≤ n) (lim : p ≤ 10) :
    realizes n p ↔
    (p=1 ∧ n=21) ∨
    (p=2 ∧ ∃ m : ℕ, 2 ≤ m ∧ n=2*m^4) ∨
    (p=5 ∧ (n=119 ∨ n=9723)) ∨ (p=10 ∧ (n=30 ∨ n=516)) := by
  constructor
  · rintro ⟨u,v,b,hc,lt,hb,s,q⟩
    have low := lower_sum hc.1
    rcases (show p=1 ∨ p=2 ∨ 3 ≤ p by omega) with rfl | rfl | hp
    · exact Or.inl ⟨rfl,tight_square hn hc.1 s lt q⟩
    · obtain ⟨m,hm,he,_,_⟩ := two_extra lt hb hc.1 s q
      exact Or.inr (Or.inl ⟨rfl,m,hm,he⟩)
    · exact Or.inr (Or.inr (bounded_excess lt hb hp lim hc.1 s q))
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,m,hm,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩)
    · exact ⟨17,26,7,pair_441,by decide,by decide,by decide,by decide⟩
    · obtain ⟨u,v,_,lt,_,_,hc,h,d,_,_⟩ := family_pair m hm
      have hb : 1 < m^3 := by
        have := Nat.pow_le_pow_left hm 3
        omega
      exact ⟨u,v,m^3,hc,lt,hb,h,by rw [d]; ring⟩
    · exact others.1
    · exact others.2.1
    · exact ⟨17,53,5,closest900,by decide,by decide,by decide,by decide⟩
    · exact others.2.2

end TriOctagon.SRGReopeningExcess
