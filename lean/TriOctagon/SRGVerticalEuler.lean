module

public import TriOctagon.SRGEulerGap
public import TriOctagon.SRGVerticalPrime
public import TriOctagon.SRGVerticalGap

/-!
# The vertical cutoff is the same at both first events

The Euler shortfall uses the actual inner radius at the first overcount.
When k+1 is prime it can vanish, so the restriction to positive drops matters.
-/
@[expose] public section
namespace TriOctagon.SRGVerticalEuler

open TriOctagon.SRGHilbert TriOctagon.SRGShared TriOctagon.SRGClosest
open TriOctagon.SRGEuler TriOctagon.SRGVerticalGap

variable {k x y n u v : ℕ}

noncomputable def atomDrop (k x y : ℕ) : ℝ :=
  radius ((x+k)*y) (x*(y+k)) - Real.sqrt (↑(x*(x+k)*(y*(y+k)) : ℕ) : ℝ)

theorem diameter (k x y : ℕ) :
    2 * radius ((x+k)*y) (x*(y+k)) = 2*(x:ℝ)*y+k*(x+y : ℝ) := by
  unfold radius
  push_cast
  ring

theorem diameter_equation (k x y : ℕ) :
    4 * (Real.sqrt (↑(x*(x+k)*(y*(y+k)) : ℕ) : ℝ))^2 +
      ((k:ℝ)*(y-x : ℝ))^2 = (2*(x:ℝ)*y+k*(x+y : ℝ))^2 := by
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem centered (k x : ℕ) : atomDrop k x x = 0 := by
  unfold atomDrop radius
  rw [mul_comm (x+k) x,←sq]
  push_cast
  rw [Real.sqrt_sq (by positivity)]
  ring

theorem same_drop (hc : Closest k x y) : atomDrop k x y = shortfall k x y := by
  have r : (x+k)*y = L k (1+y) := by unfold L; nlinarith only [hc.1]
  have s : x*(y+k) = L k (1+x) := by unfold L; nlinarith only [hc.1]
  have p : x*(x+k)*(y*(y+k)) = firstSq k x y := by
    unfold firstSq
    rw [←hc.1]
    ring
  unfold atomDrop shortfall
  rw [r,s,p]

/-- At prime successors, distinct inner marks are more than 8.5 units
below the summit. The strict integer estimate is evaluated before casting. -/
theorem prime_shortfall (hk : 322 < k) (pr : Nat.Prime (k+1))
    (hx : 1 < x) (lt : x < y) (ly : y < k) (mem : Member k (x*y))
    (least : IsLeast (Candidates k) (x*(x+k)*(y*(y+k)))) :
    17/2 < atomDrop k x y := by
  have gap : 34*(2*(x:ℝ)*y+k*(x+y : ℝ)) < ((k:ℝ)*(y-x : ℝ))^2 := by
    rw [←Nat.cast_sub lt.le]
    exact_mod_cast SRGVerticalPrime.prime_exclusion hk pr hx lt ly mem least
  have d : 17 < 2*(x:ℝ)*y+k*(x+y : ℝ) := by
    have l : 17 < 2*x*y+k*(x+y) := by nlinarith
    exact_mod_cast l
  have g := Real.sqrt_nonneg (↑(x*(x+k)*(y*(y+k)) : ℕ) : ℝ)
  unfold atomDrop
  nlinarith only [diameter k x y,diameter_equation k x y,gap,g,d]

/-- This classification applies to a minimizing inverse pair at every
integer step above 322. It includes prime successors and centered pairs. -/
theorem atom_vertical_iff (hk : 322 < k) (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) (h : x ≤ y) :
    0 < atomDrop k x y ∧ atomDrop k x y ≤ shortfall 322 17 19 ↔
      ∃ t : ℕ, 18 ≤ t ∧ t ≤ 68 ∧ k+1=t*(t+1) := by
  by_cases pr : Nat.Prime (k+1)
  · constructor
    · rintro ⟨pos,small⟩
      have lt : x < y := by
        by_contra! bad
        rw [show y=x by omega,centered] at pos
        exact (lt_irrefl _ pos)
      rw [e] at least
      have high := prime_shortfall hk pr hx lt ly m least
      exfalso
      linarith only [high,small,baseline.2]
    · rintro ⟨t,lo,_,p⟩
      have q := pr.eq_one_or_self_of_dvd t (show t ∣ k+1 from ⟨t+1,p⟩)
      exfalso
      rcases q with h1|h1 <;> nlinarith only [p,lo,h1]
  have hc := SRGEulerGap.closest_of_composite (by omega) pr least hx lx hy ly m e
  rw [same_drop hc]
  exact vertical_iff hk hc h

/-- Comparing the two stopping rules to the step-322 threshold gives
identical positive hits, even though their heights can differ. -/
theorem both_panels (hk : 322 < k) (hc : Closest k u v) (hu : u ≤ v)
    (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) (h : x ≤ y) :
    0 < shortfall k u v ∧ shortfall k u v ≤ shortfall 322 17 19 ↔
      0 < atomDrop k x y ∧ atomDrop k x y ≤ shortfall 322 17 19 :=
  (vertical_iff hk hc hu).trans (atom_vertical_iff hk least hx lx hy ly m e h).symm


/-- Every admitted Euler case is strictly below the reference shortfall.
The equality in the upper test never occurs at a later step. -/
theorem atom_strict_improvement (hk : 322 < k) (least : IsLeast (Candidates k) n)
    (hx : 1 < x) (lx : x < k) (hy : 1 < y) (ly : y < k)
    (m : Member k (x*y)) (e : n = x*(x+k)*(y*(y+k))) (h : x ≤ y)
    (range : ∃ t : ℕ, 18 ≤ t ∧ t ≤ 68 ∧ k+1=t*(t+1)) :
    0 < atomDrop k x y ∧ atomDrop k x y < shortfall 322 17 19 := by
  have odd : k%2=1 := by
    obtain ⟨t,_,_,p⟩ := range
    have a : t*(t+1)%2 = 0 := by
      rcases (show t%2=0 ∨ t%2=1 by omega) with z|z <;> rw [Nat.mul_mod,Nat.add_mod,z]
    omega
  have hc := SRGEulerGap.closest_of_odd (by omega) odd least hx lx hy ly m e
  rw [same_drop hc]
  exact strict_improvement hk hc h range

end TriOctagon.SRGVerticalEuler
