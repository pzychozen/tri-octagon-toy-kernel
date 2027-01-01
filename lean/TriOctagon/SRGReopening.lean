module

public import TriOctagon.SRGTransition
public import Mathlib.Data.Nat.Sqrt

/-!
# The step after a summit

A square step reopens the inner split for geometry. We also ask when its
horizontal separation S divides twice the radius gap k² with a square
quotient greater than one. In this case S is a square automatically.
-/

@[expose] public section
namespace TriOctagon.SRGReopening
open TriOctagon.SRGHilbert TriOctagon.SRGShared TriOctagon.SRGClosest
open TriOctagon.SRGTransition
variable {k u v b n : ℕ}

theorem reopens (hn : 2 ≤ n) (hc : Closest (n^2) u v) :
    (fiber (n^2) (Real.sqrt (firstSq (n^2) u v : ℝ))).ncard = 4 := by
  have ne : u ≠ v := by
    intro h
    obtain ⟨t,e⟩ := hc.balanced_iff.mp h
    rcases le_or_gt t n with a|a <;> nlinarith
  rw [first_count (by nlinarith) hc,ite_eq_right ne]

/-- At the first shared height, S = (v-u) k. -/
def SquareRatio (k : ℕ) : Prop :=
  ∃ n u v b : ℕ, 2 ≤ n ∧ k=n^2 ∧ Closest k u v ∧ u<v ∧
    1<b ∧ k^2 = b^2 * ((v-u)*k)

theorem square_separation (hk : 0 < k) (q : k^2 = b^2 * ((v-u)*k)) :
    k=b^2*(v-u) ∧ (v-u)*k=(b*(v-u))^2 := by
  have e : k=b^2*(v-u) := Nat.eq_of_mul_eq_mul_right hk (by rw [sq k,←mul_assoc] at q; exact q)
  exact ⟨e,by rw [e]; ring⟩

/-- A factorization whose sum is 2n+1 is as close as possible. -/
theorem tight (e : u*v = n^2+1) (s : u+v = 2*n+1) : Closest (n^2) u v := by
  refine ⟨e,?_⟩
  intro x y p
  by_contra! g
  have z := Nat.mul_self_le_mul_self (show x+y ≤ 2*n by omega)
  nlinarith only [p,z,sq_nonneg ((x:ℤ)-y)]

theorem pair_441 : Closest 441 17 26 :=
  tight (n:=21) (by decide) (by decide)

theorem step_441 : Both 441 94537612 4 ∧ SquareRatio 441 ∧
    (26-17:ℕ)*441 = 63^2 ∧ 441^2 = 7^2*63^2 :=
  ⟨both_at (by decide) pair_441 (by decide) (by decide),
    ⟨21,17,26,7,by decide,rfl,pair_441,by decide,by decide,by decide⟩,
    by decide,by decide⟩

theorem three_steps :
    Both 439 (beforeSq 439 21) 4 ∧ Both 440 (9681^2) 3 ∧ Both 441 94537612 4 :=
  ⟨four_before (n:=21) (by decide) (by decide),
    three_after (k:=439) (n:=21) (by decide) (by decide), step_441.1⟩

private theorem small_table :
    ∀ i j : Fin 21, let n := i.val; let b := j.val
      let d := n^2 / b^2
      let z := 4*(n^2+1) + d^2
      (2 ≤ n ∧ 2 ≤ b ∧ b^2*d=n^2) → (Nat.sqrt z)^2 ≠ z := by
  decide +kernel

theorem first_square_ratio : IsLeast {k | SquareRatio k} 441 := by
  refine ⟨step_441.2.1,?_⟩
  rintro k ⟨n,u,v,b,hn,rfl,hc,h,hb,q⟩
  by_contra! low
  have ln : n<21 := by nlinarith
  have p := hc.1
  have a := (square_separation (by nlinarith : 0 < n^2) q).1
  have g := Nat.le_mul_of_pos_right (b^2) (show 0 < v-u by omega)
  have lb : b<21 := by nlinarith
  have t := small_table ⟨n,ln⟩ ⟨b,lb⟩
  dsimp only at t
  have w : n^2 / b^2 = v-u := by
    rw [a,Nat.mul_div_cancel_left _ (by positivity)]
  rw [w] at t
  have c := t ⟨hn,hb,a.symm⟩
  have z : 4*(n^2+1)+(v-u)^2=(v+u)^2 := by
    have f : v-u+u=v := by omega
    nlinarith [congrArg (fun r : ℕ => r^2) f,congrArg (fun r : ℕ => r*u) f]
  rw [z,Nat.sqrt_eq'] at c
  exact c rfl

/-- An infinite collection of reopenings with explicitly balanced sums.
The factor difference is 2m+1, which is 9 at m = 4. -/
theorem reopening_family (m : ℕ) :
    Closest ((m^2+m+1)^2) (m^2+1) ((m+1)^2+1) ∧
      (m+1)^2+1 = m^2+1+(2*m+1) :=
  ⟨tight (by ring) (by ring),by ring⟩

/-- Among the pairs with the smallest arithmetically possible sum, the
square quotient singles out 441. -/
theorem tight_square (hn : 2 ≤ n) (p : u*v = n^2+1) (s : u+v = 2*n+1)
    (lt : u < v) (q : n^2 = b^2*(v-u)) : n=21 := by
  let a := v-u
  have d : a+u=v := by unfold a; omega
  have e : a^2+3 = 4*n := by
    nlinarith only [p,congrArg (fun z : ℕ => z^2) s,
      congrArg (fun z : ℕ => z^2) d,congrArg (fun z : ℕ => z*u) d]
  have h : 9 = a*(16*b^2-(a^3+6*a)) := by
    have g : a*(16*b^2)=9+a*(a^3+6*a) := by
      change n^2 = b^2*a at q
      nlinarith only [q,congrArg (fun z : ℕ => z^2) e]
    rw [Nat.mul_sub,g]
    omega
  have small : a ≤ 9 := by
    have pos : 0 < 16*b^2-(a^3+6*a) :=
      Nat.pos_of_mul_pos_left (show 0 < a*(16*b^2-(a^3+6*a)) by omega)
    exact (Nat.le_mul_of_pos_right a pos).trans h.ge
  have g : n^2 = b^2*a := q
  have h9 : a ∣ 9 := ⟨_,h⟩
  have t : a=1 ∨ a=3 ∨ a=9 := by
    interval_cases a <;> omega
  rcases t with w|w|w <;> rw [w] at e g
  · omega
  · have z : n=3 := by omega
    rcases le_or_gt b 1 with h|h <;> nlinarith
  · omega

theorem another_ratio : SquareRatio 1024 := by
  have c : Closest 1024 25 41 := by
    refine ⟨rfl,?_⟩
    intro x y p
    have odd : x%2=1 ∧ y%2=1 := by
      have z : (x*y)%2=1 := by omega
      rw [Nat.mul_mod] at z
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] at z <;>
        simp only [zero_mul, Nat.zero_mod, one_mul, Nat.mod_mod] at z <;> omega
    by_contra! g
    have z := Nat.mul_self_le_mul_self (show x+y ≤ 64 by omega)
    nlinarith only [p,z,sq_nonneg ((x:ℤ)-y)]
  exact ⟨32,25,41,8,by decide,rfl,c,by decide,by decide,by decide⟩

end TriOctagon.SRGReopening
