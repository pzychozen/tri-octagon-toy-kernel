module

public import TriOctagon.SRGInnerGap
public import TriOctagon.SRGEuler

/-!
# The positive offset threshold for the first Euler overcount

At odd steps the first overcount uses the closest factor pair. An inverse
pair one apart forces an odd step. These implications transfer the seven
positive small offsets to the atomic rule without an exhaustive search.
-/

@[expose] public section
namespace TriOctagon.SRGEulerGap

open TriOctagon.SRGHilbert TriOctagon.SRGClosest TriOctagon.SRGShared
open TriOctagon.SRGEuler TriOctagon.SRGInnerGap

variable {k x y n : ℕ}

theorem inner_position (k : ℕ) (h : x ≤ y) :
    2 * position ((x+k)*y) (x*(y+k)) = (↑((y-x)*k : ℕ) : ℝ) := by
  unfold position
  rw [Nat.cast_mul (y-x) k, Nat.cast_sub h]
  push_cast
  ring

theorem consecutive_odd (m : Member k (x*(x+1))) : k%2 = 1 := by
  obtain ⟨i,e⟩ := m
  have p : x*(x+1)%2 = 0 := by
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
      rw [Nat.mul_mod,Nat.add_mod,h]
  have g : k*(i:ℕ)%2 = 1 := by omega
  rw [Nat.mul_mod] at g
  by_contra! bad
  rw [show k%2=0 by omega,zero_mul] at g
  omega

/-- If the two first events agree, the winning residues are the closest
factors themselves. No coprimality of these two factors is required. -/
theorem closest_of_composite (hk : 1 < k) (hp : ¬Nat.Prime (k+1))
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) : Closest k x y := by
  obtain ⟨u,v,hc⟩ := exists_closest k
  have eq := ((inverse_residue_minimum hk).mpr least).unique ((first_shared_agrees hk hc).mpr hp)
  have corner : (L k 1,L k (1+u+v+k)) ∈ fiber k (Real.sqrt (n : ℝ)) := by
    rw [eq,first_fiber hk hc]
    exact Set.mem_insert _ _
  rw [first_over_fiber hk least hx lx hy ly m e] at corner
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at corner
  have lu : x*y ≤ x*(y+k) := Nat.mul_le_mul_left _ (by omega)
  have lv : x*y ≤ (x+k)*y := Nat.mul_le_mul_right _ (by omega)
  have gu : x*y ≤ (x+k)*(y+k) := Nat.mul_le_mul (by omega) (by omega)
  have top : x*y ≤ L k 1 := by omega
  simp only [L,mul_one] at top
  obtain ⟨i,t⟩ := m
  have hi : 0 < i := by
    by_contra! bad
    rw [show i=0 by omega,mul_zero] at t
    nlinarith
  have prod : x*y = k+1 := by have := Nat.le_mul_of_pos_right k hi; omega
  have long : (x+k)*(y+k) = (k+u)*(k+v) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < k+1 by omega)
    calc
      _ = x*y*((x+k)*(y+k)) := by rw [prod]
      _ = n := by rw [e]; ring
      _ = _ := eq
  have add : x+y = u+v :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) (by nlinarith only [long,prod,hc.1])
  exact ⟨prod, fun a b p => add ▸ hc.2 a b p⟩

theorem closest_of_odd (hk : 1 < k) (odd : k%2=1)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) : Closest k x y := by
  have hp : ¬Nat.Prime (k+1) := by
    intro p
    have := p.eq_one_or_self_of_dvd 2 (show 2 ∣ k+1 from ⟨(k+1)/2,by omega⟩)
    omega
  exact closest_of_composite hk hp least hx lx hy ly m e

/-- This list concerns positive offsets. Additional diagonal winners can
occur when k+1 is prime, so the zero-offset statement differs. -/
theorem seven_steps (hk : 322 < k) (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) (h : x ≤ y) :
    0 < (y-x)*k ∧ (y-x)*k ≤ 2*322 ↔
      k=341 ∨ k=379 ∨ k=419 ∨ k=461 ∨ k=505 ∨ k=551 ∨ k=599 := by
  by_cases odd : k%2=1
  · exact SRGInnerGap.seven_steps hk (closest_of_odd (by omega) odd least hx lx hy ly m e) h
  constructor
  · rintro ⟨pos,small⟩
    have low := Nat.pos_of_mul_pos_right pos
    have high := (Nat.mul_lt_mul_right (by omega : 0<k)).mp
      (show (y-x)*k < 2*k by omega)
    have diff : y=x+1 := by omega
    rw [diff] at m
    exact (odd (consecutive_odd m)).elim
  · omega

theorem first_five : IsLeast {z | Over 5 z} 336 ∧
    (fiber 5 (Real.sqrt 336)).ncard = 4 := by
  have hc : Closest 5 2 3 := near_closest rfl (by decide) (by decide)
  have hp : ¬Nat.Prime (5+1) := by decide
  have a := (first_shared_agrees (by decide : 1<5) hc).mpr hp
  have b := first_count (by decide : 1<5) hc
  norm_num [firstSq] at a b
  exact ⟨a,b⟩

theorem first_six : IsLeast {z | Over 6 z} 3025 ∧
    (fiber 6 (Real.sqrt 3025)).ncard = 3 := by
  have least : IsLeast (Candidates 6) 3025 := by
    refine ⟨⟨5,5,by decide,by decide,by decide,by decide,⟨4,rfl⟩,rfl⟩,?_⟩
    rintro z ⟨u,v,hu,lu,hv,lv,⟨i,p⟩,rfl⟩
    interval_cases u <;> interval_cases v <;> omega
  have a := (inverse_residue_minimum (by decide : 1<6)).mpr least
  have b := first_over_count (x:=5) (y:=5) (by decide : 1<6)
    least (by decide) (by decide) (by decide) (by decide) ⟨4,rfl⟩ rfl
  norm_num at b
  exact ⟨a,b⟩

/-- The change from four to three ordered starts at the first overcount
can occur even when the first shared height retains four starts. -/
theorem five_to_six :
    (fiber 5 (Real.sqrt 336)).ncard = 4 ∧ (fiber 6 (Real.sqrt 3025)).ncard = 3 ∧
    IsLeast {h | Shared 6 h} (Real.sqrt 637) ∧
    (fiber 6 (Real.sqrt 637)).ncard = 4 ∧ ¬∃ t : ℕ, 5+2 = t^2 := by
  have hc : Closest 6 1 (6+1) := prime_closest (by decide)
  have a := first_least (by decide : 1<6) hc
  have b := first_count (by decide : 1<6) hc
  norm_num [firstSq] at a b
  refine ⟨first_five.2,first_six.2,a,b,?_⟩
  rintro ⟨t,e⟩
  rcases (show t ≤ 2 ∨ 3 ≤ t by omega) with h|h <;> nlinarith

end TriOctagon.SRGEulerGap
