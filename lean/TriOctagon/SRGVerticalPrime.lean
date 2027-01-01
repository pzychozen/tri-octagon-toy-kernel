module

public import TriOctagon.SRGEuler
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.IntervalCases

/-! Exclude extra small vertical shortfalls at prime successors. -/
@[expose] public section
namespace TriOctagon.SRGVerticalPrime
open TriOctagon.SRGHilbert TriOctagon.SRGEuler

variable {k x y m a z : ℕ}

theorem square_not_two_three (z : ℕ) : z*z % 3 ≠ 2 := by
  rw [Nat.mul_mod]
  have : z%3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases z%3 <;> decide

theorem square_not_two_four (z : ℕ) : z*z % 4 ≠ 2 := by
  rw [Nat.mul_mod]
  have : z%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases z%4 <;> decide

theorem square_not_three_seven (z : ℕ) : z*z % 7 ≠ 3 := by
  rw [Nat.mul_mod]
  have : z%7 < 7 := Nat.mod_lt _ (by decide)
  interval_cases z%7 <;> decide

theorem square_not_six_eight (z : ℕ) : z*z % 8 ≠ 6 := by
  rw [Nat.mul_mod]
  have : z%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases z%8 <;> decide

theorem three_competitor (hk : 322 < k) (res : k%3 = 1)
    (least : IsLeast (Candidates k) (x*(x+k)*(y*(y+k)))) :
    x*y < 4*k := by
  let z := (2*k+1)/3
  have ez : 3*z = 1+k*2 := by unfold z; omega
  have h := least.2 (show 3*(3+k)*(z*(z+k)) ∈ Candidates k from
    ⟨3,z,by decide,by omega,by omega,by omega,⟨2,ez⟩,rfl⟩)
  have up : 3*(3+k)*(z*(z+k)) < 4*k*k^2 := by
    have e : 3 * (3*(3+k)*(z*(z+k))) = (1+k*2)*(k+3)*(5*k+1) := by
      rw [show 5*k+1 = 3*(z+k) by omega, ← ez]
      ring
    have l : 323*k^2 ≤ k^3 := by nlinarith only [Nat.mul_le_mul_right (k^2) hk]
    have l' : k ≤ k^2 := by nlinarith
    nlinarith only [e,l,l',hk]
  by_contra! bad
  have lo := Nat.mul_le_mul bad (show k^2 ≤ (x+k)*(y+k) by nlinarith)
  nlinarith only [lo,up,h]

theorem seven_competitor (hk : 322 < k) (unit : Nat.Coprime 7 k)
    (least : IsLeast (Candidates k) (x*(x+k)*(y*(y+k)))) :
    x*y < 15*k := by
  obtain ⟨w,hw,ew⟩ := Nat.exists_mul_mod_eq_one_of_coprime unit (by omega)
  have big : 1 < w := by
    by_contra! le
    interval_cases w
    · simp at ew
    · rw [mul_one,Nat.mod_eq_of_lt (by omega : 7 < k)] at ew
      omega
  have mem : Member k (7*w) :=
    (member_mod (by omega : 1<k)).mpr (ew.trans (Nat.mod_eq_of_lt (by omega : 1<k)).symm)
  have h := least.2 (show 7*(7+k)*(w*(w+k)) ∈ Candidates k from
    ⟨7,w,by decide,by omega,big,hw,mem,rfl⟩)
  have up : 7*(7+k)*(w*(w+k)) < 15*k*k^2 := by
    have l := Nat.mul_lt_mul_of_pos_right (show 14*(7+k) < 15*k by omega)
      (show 0<k^2 by positivity)
    have hi := Nat.mul_le_mul_left (7*(7+k)) (show w*(w+k) ≤ 2*k^2 by nlinarith)
    nlinarith only [hi,l]
  by_contra! bad
  have lo := Nat.mul_le_mul bad (show k^2 ≤ (x+k)*(y+k) by nlinarith)
  nlinarith only [lo,up,h]

theorem no_two (hk : 322 < k) (pr : Nat.Prime (k+1)) (ev : k%2=0)
    (hx : 1 < x) (g : x*(x+2) = 1+k*m)
    (small : x*(x+2) < 4*k) : False := by
  have lo : 1 < m := by
    by_contra! le
    interval_cases m
    · nlinarith
    · have dv : x ∣ k+1 := ⟨x+2,by nlinarith⟩
      have := pr.eq_one_or_self_of_dvd x dv
      rcases this with e|e <;> nlinarith
  have hi : m < 4 := by
    by_contra! l
    nlinarith only [g,small,Nat.mul_le_mul_left k l]
  have sq : (x+1)*(x+1) = k*m+2 := by nlinarith only [g]
  have r : k%4 ≠ 0 := by
    intro bad
    apply square_not_two_four (x+1)
    rw [sq,Nat.add_mod,Nat.mul_mod,bad]
    simp
  interval_cases m
  · exact square_not_six_eight (x+1) (by omega)
  · exact square_not_two_three (x+1) (by omega)


theorem separation_cases (hk : 322 < k) (pr : Nat.Prime (k+1))
    (lt : x < y) (ly : y < k) (mem : Member k (x*y))
    (bad : (k*(y-x))^2 ≤ 34*(2*x*y+k*(x+y))) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 5 ∧ y = x+2*a := by
  have ev : k%2=0 := by
    obtain ⟨t,ht⟩ := pr.odd_of_ne_two (by omega)
    omega
  obtain ⟨m,hm⟩ := mem
  have odd : x*y%2=1 := by
    rw [hm,Nat.add_mod,Nat.mul_mod,ev]
    simp
  rw [Nat.mul_mod] at odd
  have ox : x%2 = 1 := by
    by_contra! ng
    rw [show x%2=0 by omega,zero_mul] at odd
    omega
  have oy : y%2 = 1 := by
    rw [ox,one_mul] at odd
    omega
  have up : 2*x*y+k*(x+y) ≤ 4*k^2 := by
    nlinarith only [Nat.mul_le_mul (show x ≤ k by omega) ly.le,
      Nat.mul_le_mul_left k (show x+y≤2*k by omega)]
  have sep : y-x < 12 := by
    by_contra! big
    have lo := Nat.pow_le_pow_left (Nat.mul_le_mul_left k big) 2
    nlinarith only [bad,lo,up,show 0 < k^2 by positivity]
  exact ⟨(y-x)/2,by omega,by omega,by omega⟩

theorem three_remainder (hk : 322 < k) (pr : Nat.Prime (k+1))
    (ha : 1 ≤ a) (ua : a ≤ 5) (na : a ≠ 3)
    (sq : z*z = k*m+1+a*a) : k%3=1 := by
  have h : k%3≠2 := by
    intro e
    have := pr.eq_one_or_self_of_dvd 3 (show 3 ∣ k+1 from ⟨(k+1)/3,by omega⟩)
    omega
  by_contra! ng
  have km : k*m%3=0 := by
    rw [Nat.mul_mod,show k%3=0 by omega,zero_mul]
    rfl
  apply square_not_two_three z
  interval_cases a <;> omega

theorem seven_unit (sq : z*z = k*m+1+3*3) : Nat.Coprime 7 k := by
  apply (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr
  intro dv
  have km : k*m%7=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv m)
  exact square_not_three_seven z (by omega)

theorem upper_radius_three (hk : 322 < k) (sum : y ≤ x+10) (lt : x < y)
    (small : x*y < 4*k) : 5*(2*x*y+k*(x+y)) < 2*k^2 := by
  have lo : 322*k < k^2 := by nlinarith
  have lin : 3*(x+y) < k := by
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 2
    have q : (x+y)^2 ≤ 4*x*y+100 := by nlinarith
    nlinarith only [h,q,lo,hk,small]
  nlinarith only [Nat.mul_le_mul_left k lin.le,small,lo,hk]

theorem upper_radius_seven (hk : 322 < k) (sum : y ≤ x+10) (lt : x < y)
    (small : x*y < 15*k) : 3*(2*x*y+k*(x+y)) < 2*k^2 := by
  have lo : 322*k < k^2 := by nlinarith
  have lin : 2*(x+y) < k := by
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 2
    have q : (x+y)^2 ≤ 4*x*y+100 := by nlinarith
    nlinarith only [h,q,lo,hk,small]
  nlinarith only [Nat.mul_le_mul_left k lin.le,small,lo,hk]

/-- If k+1 is prime, no distinct minimizing pair can lie within a vertical
distance of 8.5 of the smaller summit. Here the offset is k*(y-x)/2 and
the radius is (2*x*y+k*(x+y))/2. This stronger polynomial estimate suffices. -/
theorem prime_exclusion (hk : 322 < k) (pr : Nat.Prime (k+1))
    (hx : 1 < x) (lt : x < y) (ly : y < k) (mem : Member k (x*y))
    (least : IsLeast (Candidates k) (x*(x+k)*(y*(y+k)))) :
    34*(2*x*y+k*(x+y)) < (k*(y-x))^2 := by
  by_contra! bad
  obtain ⟨a,ha,ua,e⟩ := separation_cases hk pr lt ly mem bad
  obtain ⟨m,hm⟩ := mem
  have sq : (x+a)*(x+a) = k*m+1+a*a := by
    rw [e] at hm
    nlinarith only [hm]
  by_cases six : a = 3
  · subst a
    have small := seven_competitor hk (seven_unit sq) least
    have up := upper_radius_seven hk (by omega) lt small
    rw [show y-x=6 by omega] at bad
    nlinarith only [up,bad,Nat.zero_le (k^2)]
  have small := three_competitor hk (three_remainder hk pr ha ua six sq) least
  by_cases two : a=1
  · have ev : k%2=0 := by
      obtain ⟨t,ht⟩ := pr.odd_of_ne_two (by omega)
      omega
    rw [show y=x+2 by omega] at hm small
    exact no_two hk pr ev hx hm small
  have up := upper_radius_three hk (by omega) lt small
  have lo := Nat.pow_le_pow_left (Nat.mul_le_mul_left k (show 4 ≤ y-x by omega)) 2
  nlinarith only [lo,up,bad,Nat.zero_le (k^2)]

end TriOctagon.SRGVerticalPrime
