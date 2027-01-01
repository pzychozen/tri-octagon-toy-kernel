module

public import SRGReopeningPairs

/-!
# An infinite family beginning at 1024

At a square step n² the minimum possible factor sum of n²+1 is at least
2n+1. Requiring the quotient to be a square leaves 441 for excess one,
and exactly the steps 4m⁸ (m ≥ 2) for excess two.
-/

@[expose] public section
namespace TriOctagon.SRGReopeningFamily

open TriOctagon.SRGClosest TriOctagon.SRGTransition TriOctagon.SRGReopening

theorem lower_sum {n x y : ℕ} (f : x*y = n^2+1) : 2*n+1 ≤ x+y := by
  by_contra! bad
  have z := Nat.mul_self_le_mul_self (show x+y ≤ 2*n by omega)
  nlinarith only [f,z,sq_nonneg ((x:ℤ)-y)]

/-- For even n a sum of 2n+1 is impossible since both factors are odd. -/
theorem even_min {n u v : ℕ} (even : n%2 = 0) (f : u*v = n^2+1)
    (s : u+v = 2*n+2) : Closest (n^2) u v := by
  refine ⟨f,?_⟩
  intro x y p
  have odd : (x*y)%2 = 1 := by
    rw [p,Nat.add_mod,sq,Nat.mul_mod,even]
  rw [Nat.mul_mod] at odd
  have low := lower_sum p
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] at odd <;>
    simp only [zero_mul, Nat.zero_mod, one_mul, Nat.mod_mod] at odd <;> omega

/-- For any square-step ratio, the factor difference itself is a square. -/
theorem split_root {b n d : ℕ} (hb : 1 < b) (q : n^2 = b^2*d) :
    ∃ a : ℕ, d = a^2 ∧ n = b*a := by
  obtain ⟨a,h⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show b^2 ∣ n^2 from ⟨d,q⟩)
  rw [h,mul_pow] at q
  exact ⟨a,(Nat.eq_of_mul_eq_mul_left (by positivity) q).symm,h⟩

theorem two_extra {n u v b : ℕ} (huv : u < v) (hb : 1 < b)
    (f : u*v = n^2+1) (s : u+v = 2*n+2) (q : n^2 = b^2*(v-u)) :
    ∃ m : ℕ, 2 ≤ m ∧ n = 2*m^4 ∧ b = m^3 ∧ v-u = 4*m^2 := by
  obtain ⟨a,ha,hn⟩ := split_root hb q
  have h : u+a^2 = v := by omega
  have even : a%2 = 0 := by
    have h2 : a^2%2 = 0 := by omega
    rw [sq,Nat.mul_mod] at h2
    by_contra! g
    rw [show a%2 = 1 by omega] at h2
    contradiction
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have diff : v-u = 4*m^2 := by rw [ha]; ring
  have hn' : n = 2*m^4 := by
    nlinarith only [f,congrArg (fun z : ℕ => z^2) s,
      congrArg (fun z : ℕ => z^2) h,congrArg (fun z : ℕ => z*u) h]
  have mp : 0 < m := by
    by_contra! z
    rw [show m=0 by omega] at diff
    norm_num at diff
    omega
  have hb' : b = m^3 := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2*m) (by
    rw [← hn,hn']; ring)
  have hm : 2 ≤ m := by
    by_contra! bad
    rw [show m=1 by omega] at hb'
    norm_num at hb'
    omega
  exact ⟨m,hm,hn',hb',diff⟩

/-- No pair at this fixed difference permits a larger square step. -/
theorem even_gap_bound {n u v m : ℕ} (f : u*v = n^2+1) (lt : u < v)
    (d : v-u = 4*m^2) : n ≤ 2*m^4 ∧ (n = 2*m^4 ↔ u+v = 2*n+2) := by
  have h : u+4*m^2 = v := by omega
  have a : 2*n+2 ≤ u+v := by have := lower_sum f; omega
  have e : (u+v)^2 = 4*(n^2+1)+16*m^4 := by
    nlinarith only [f,congrArg (fun z : ℕ => z^2) h,congrArg (fun z : ℕ => z*u) h]
  have l := Nat.mul_self_le_mul_self a
  refine ⟨by nlinarith only [e,l],?_,?_⟩
  · intro g
    apply Nat.mul_self_inj.mp
    nlinarith only [e,g]
  · intro g
    rw [g] at e
    nlinarith only [e]

/-- A closest pair with the largest possible n at that difference.
The last two equalities give the inner separation and the square quotient. -/
theorem family_pair (m : ℕ) (hm : 2 ≤ m) :
    ∃ u v : ℕ, 1 < u ∧ u < v ∧ u+2*m^2 = 2*m^4+1 ∧
      v = 2*m^4+1+2*m^2 ∧ Closest ((2*m^4)^2) u v ∧
      u+v = 2*(2*m^4)+2 ∧ v-u = 4*m^2 ∧
      (v-u)*(2*m^4)^2 = (4*m^5)^2 ∧
      ((2*m^4)^2)^2 = (m^3)^2*((v-u)*(2*m^4)^2) := by
  let u := 2*m^4+1-2*m^2
  let v := 2*m^4+1+2*m^2
  have mp : 1 < m^2 := by nlinarith
  have g : m^2 < m^4 := by nlinarith
  have hu : u+2*m^2 = 2*m^4+1 := by unfold u; omega
  have hv : v = 2*m^4+1+2*m^2 := rfl
  have h : u+v = 2*(2*m^4)+2 := by omega
  have d : v-u = 4*m^2 := by omega
  have f : u*v = (2*m^4)^2+1 := by
    rw [hv]
    nlinarith only [congrArg (fun z : ℕ => z*(2*m^4+1+2*m^2)) hu]
  refine ⟨u,v,by omega,by omega,hu,hv,even_min (by omega) f h,h,d,?_,?_⟩ <;>
    rw [d] <;> ring

/-- These square steps have four ordered starts. The first Euler overcount
and the first shared geometric product coincide throughout the family. -/
theorem family (m : ℕ) (hm : 2 ≤ m) :
    SquareRatio (4*m^8) ∧
    Both (4*m^8) (firstSq (4*m^8) (2*m^4+1-2*m^2) (2*m^4+1+2*m^2)) 4 := by
  obtain ⟨u,v,hu,lt,p,r,hc,_,_,_,q⟩ := family_pair m hm
  rw [show 4*m^8 = (2*m^4)^2 by ring,show 2*m^4+1-2*m^2 = u by omega,← r]
  have hn : 2 ≤ 2*m^4 := by
    have := Nat.pow_le_pow_left hm 4
    omega
  have hb : 1 < m^3 := by
    have := Nat.pow_le_pow_left hm 3
    omega
  refine ⟨⟨2*m^4,u,v,m^3,hn,rfl,hc,lt,hb,q⟩,?_⟩
  have c := both_at (by nlinarith : 1 < (2*m^4)^2) hc hu (by omega)
  rw [ite_eq_right (ne_of_lt lt)] at c
  exact c

/-- Complete classification when the closest sum exceeds 2n by at most two. -/
theorem near_minimum (n : ℕ) (hn : 2 ≤ n) :
    (∃ u v b : ℕ, Closest (n^2) u v ∧ u < v ∧ 1 < b ∧
      u+v ≤ 2*n+2 ∧ n^2 = b^2*(v-u)) ↔
      n = 21 ∨ ∃ m : ℕ, 2 ≤ m ∧ n = 2*m^4 := by
  constructor
  · rintro ⟨u,v,b,hc,lt,hb,s,q⟩
    have low := lower_sum hc.1
    rcases (show u+v = 2*n+1 ∨ u+v = 2*n+2 by omega) with h|h
    · exact Or.inl (tight_square hn hc.1 h lt q)
    · obtain ⟨m,hm,g,_,_⟩ := two_extra lt hb hc.1 h q
      exact Or.inr ⟨m,hm,g⟩
  · rintro (rfl | ⟨m,hm,rfl⟩)
    · exact ⟨17,26,7,pair_441,by decide,by decide,by decide,by decide⟩
    · obtain ⟨u,v,_,lt,_,_,hc,h,d,_,_⟩ := family_pair m hm
      have hb : 1 < m^3 := by
        have := Nat.pow_le_pow_left hm 3
        omega
      exact ⟨u,v,m^3,hc,lt,hb,h.le,by rw [d]; ring⟩

end TriOctagon.SRGReopeningFamily
