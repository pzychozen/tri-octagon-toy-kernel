module

public import TriOctagon.SRGClosest
public import Mathlib.Tactic.IntervalCases

/-!
# Small inner offsets at the first shared height

The horizontal separation is twice the offset from the vertical axis.
Using that doubled quantity keeps the threshold tests exact even at odd steps.
-/

@[expose] public section
namespace TriOctagon.SRGInnerGap

open TriOctagon.SRGClosest TriOctagon.SRGShared

variable {k u v : ℕ}

/-- Position of the right inner mark at the first shared height, using
the ordered pair of factors in the classification by closest divisors. -/
theorem inner_position (k : ℕ) (h : u ≤ v) :
    2 * position (L k (1+v)) (L k (1+u)) = (↑((v-u)*k : ℕ) : ℝ) := by
  unfold position L
  rw [Nat.cast_mul, Nat.cast_sub h]
  push_cast
  ring

/-- Two positive factors differing by at most two minimize the sum
among all factorizations of their product. -/
theorem near_closest (p : u*v = k+1) (h : u ≤ v) (d : v ≤ u+2) : Closest k u v := by
  refine ⟨p, ?_⟩
  intro a b e
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
  have hb : 0 < b := Nat.pos_of_mul_pos_left (show 0 < a*b by omega)
  have bd : u*u + v*v ≤ 2*u*v + 4 := by
    rcases (show v=u ∨ v=u+1 ∨ v=u+2 by omega) with rfl|rfl|rfl <;> nlinarith
  by_contra! lt
  have z := Nat.mul_le_mul lt lt
  nlinarith only [ha,hb,p,e,bd,z,sq_nonneg ((a:ℤ)-b)]

theorem one_apart_iff (hc : Closest k u v) (h : u ≤ v) :
    v = u+1 ↔ ∃ n : ℕ, k+1 = n*(n+1) := by
  constructor
  · rintro rfl
    exact ⟨u,hc.1.symm⟩
  · rintro ⟨n,p⟩
    have := hc.unique (near_closest p.symm (by omega) (by omega))
    omega

theorem two_apart_iff (hk : 3 ≤ k) (hc : Closest k u v) (h : u ≤ v) :
    v = u+2 ↔ ∃ n : ℕ, 3 ≤ n ∧ k+2 = n^2 := by
  constructor
  · rintro rfl
    have e := hc.1
    refine ⟨u+1, ?_, by nlinarith⟩
    by_contra! small
    nlinarith
  · rintro ⟨n,hn,p⟩
    have q : (n-1)*(n+1) = k+1 := by
      have r : n-1+1 = n := by omega
      nlinarith [congrArg (fun x : ℕ => x*(n+1)) r]
    have := hc.unique (near_closest q (by omega) (by omega))
    omega

/-- An inner offset at most one progression step admits precisely three forms. -/
theorem offset_le_step_iff (hk : 3 ≤ k) (hc : Closest k u v) (h : u ≤ v) :
    (v-u)*k ≤ 2*k ↔
      (∃ n : ℕ, k+1 = n^2) ∨ (∃ n : ℕ, k+1 = n*(n+1)) ∨
      (∃ n : ℕ, 3 ≤ n ∧ k+2 = n^2) := by
  rw [mul_le_mul_iff_left₀ (by omega : 0 < k), ← hc.balanced_iff,
    ← one_apart_iff hc h, ← two_apart_iff hk hc h]
  omega

/-- A positive offset at most 322 above step 322 forces consecutive factors. -/
theorem positive_offset_322 (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    0 < (v-u)*k ∧ (v-u)*k ≤ 2*322 ↔
      ∃ n : ℕ, 18 ≤ n ∧ n ≤ 24 ∧ k+1 = n*(n+1) := by
  constructor
  · rintro ⟨pos,small⟩
    have bound : (v-u)*k < 2*k := by omega
    have low := Nat.pos_of_mul_pos_right pos
    have high := (Nat.mul_lt_mul_right (by omega : 0<k)).mp bound
    have e : v = u+1 := by omega
    rw [show v-u = 1 by omega,one_mul] at small
    have p : k+1 = u*(u+1) := by rw [←hc.1,e]
    refine ⟨u, ?_, ?_, p⟩ <;> by_contra! bad <;> nlinarith
  · rintro ⟨n,_,hi,p⟩
    have := (one_apart_iff hc h).mpr ⟨n,p⟩
    rw [show v-u = 1 by omega,one_mul]
    constructor
    · omega
    · nlinarith

theorem offset_322_iff (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    (v-u)*k ≤ 2*322 ↔
      (∃ n : ℕ, k+1 = n^2) ∨ (∃ n : ℕ, 18 ≤ n ∧ n ≤ 24 ∧ k+1 = n*(n+1)) := by
  rw [←hc.balanced_iff, ←positive_offset_322 hk hc h]
  have z : (v-u)*k = 0 ↔ u=v := by rw [Nat.mul_eq_zero]; omega
  omega

/-- Exhaustive list for positive offsets. No upper bound on k is assumed. -/
theorem seven_steps (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    0 < (v-u)*k ∧ (v-u)*k ≤ 2*322 ↔
      k=341 ∨ k=379 ∨ k=419 ∨ k=461 ∨ k=505 ∨ k=551 ∨ k=599 := by
  rw [positive_offset_322 hk hc h]
  constructor
  · rintro ⟨n,lo,hi,e⟩
    interval_cases n <;> omega
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨18,by decide⟩
    · exact ⟨19,by decide⟩
    · exact ⟨20,by decide⟩
    · exact ⟨21,by decide⟩
    · exact ⟨22,by decide⟩
    · exact ⟨23,by decide⟩
    · exact ⟨24,by decide⟩

/-- Compare twice the radius gap to its value at step 322. -/
theorem radius_baseline (k : ℕ) : k^2 ≤ 322^2 ↔ k ≤ 322 := by
  constructor <;> intro h <;> by_contra! e <;> nlinarith

/-- Compare twice the radius gap to twice 322. -/
theorem radius_absolute (k : ℕ) : k^2 ≤ 2*322 ↔ k ≤ 25 := by
  constructor <;> intro h <;> by_contra! e <;> nlinarith

end TriOctagon.SRGInnerGap
