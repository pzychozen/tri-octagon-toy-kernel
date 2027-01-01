import OneTick
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
Observer origins for the normalized area of a triad.
The observer subtracts its origin after the native dynamics have acted.
-/
noncomputable section
namespace TriOctagon.VesicaOrigins
open Native Readouts Magnetic Alternating Native309 OneTick

def view (z : Triad) (o : ℂ) : Triad := fun j => z j - o
def collapsed (z : Triad) : Prop := z 0 = z 1 ∧ z 0 = z 2
def optimal (z : Triad) (o : ℂ) : Prop :=
  0 < intensity (view z o) ∧ areaMean (view z o) = 1/12

def delta (z : Triad) : ℂ := Graph.mean z ^ 2 - bilinear z / 3
def offset (z : Triad) := delta z ^ (((2 : ℕ) : ℂ)⁻¹)
def plus (z : Triad) := Graph.mean z + offset z
def minus (z : Triad) := Graph.mean z - offset z

theorem spread_square (z : Triad) : offset z ^ 2 = delta z :=
  Complex.cpow_nat_inv_pow (delta z) (by decide : (2 : ℕ) ≠ 0)

theorem complete (z : Triad) (o : ℂ) :
    bilinear (view z o) = 3 * ((o - Graph.mean z)^2 - delta z) := by
  unfold delta Graph.mean Graph.total bilinear view
  ring

theorem all_roots (z : Triad) (o : ℂ) :
    bilinear (view z o) = 0 ↔ o = plus z ∨ o = minus z := by
  rw [complete, mul_eq_zero, or_iff_right (by norm_num : (3:ℂ) ≠ 0),
    sub_eq_zero, ← spread_square, sq_eq_sq_iff_eq_or_eq_neg]
  unfold plus minus
  constructor
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (h|h)
    · left; linear_combination h
    · right; linear_combination h

theorem split (z : Triad) : plus z = minus z ↔ delta z = 0 := by
  rw [← spread_square, sq_eq_zero_iff]
  unfold plus minus
  constructor
  · intro h; linear_combination h/2
  · intro h; rw [h, add_zero, sub_zero]

theorem positive (z : Triad) (h : ¬ collapsed z) (o : ℂ) :
    0 < intensity (view z o) := by
  let p := view z o
  have a := Complex.normSq_nonneg (p 0)
  have b := Complex.normSq_nonneg (p 1)
  have c := Complex.normSq_nonneg (p 2)
  change 0 < Complex.normSq (p 0) + Complex.normSq (p 1) + Complex.normSq (p 2)
  by_contra! hh
  have d (i : ZMod 3) : z i = o := by
    apply sub_eq_zero.mp
    apply Complex.normSq_eq_zero.mp
    change Complex.normSq (p i) = 0
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases cases with rfl|rfl|rfl <;> linarith
  exact h ⟨(d 0).trans (d 1).symm, (d 0).trans (d 2).symm⟩

theorem collapsed_area (z : Triad) (h : collapsed z) (o : ℂ) :
    areaMean (view z o) = 0 := by
  have area0 (w : ℂ) : area w w = 0 := by simp [area]
  simp [areaMean, chiralSq, cA, cB, cC, view, ← h.1, ← h.2, area0]

theorem classify (z : Triad) (o : ℂ) :
    optimal z o ↔ ¬ collapsed z ∧ (o = plus z ∨ o = minus z) := by
  by_cases h : collapsed z
  · simp [optimal, collapsed_area z h, h]
  · have p := positive z h o
    rw [optimal, saturation _ p, all_roots]
    simp [p,h]

def d2 (z : Triad) (i j : ZMod 3) : ℝ := Complex.normSq (z i - z j)
def equisided (z : Triad) : Prop := d2 z 0 1 = d2 z 0 2 ∧ d2 z 0 1 = d2 z 1 2

theorem delta_sides (z : Triad) :
    delta z = -2/9 * ((z 0-z 1)^2 + (z 0-z 2)^2 - (z 0-z 1)*(z 0-z 2)) := by
  unfold delta Graph.mean Graph.total bilinear
  ring

set_option maxHeartbeats 800000 in
theorem shape (a b : ℂ) :
    81 * Complex.normSq (-2/9 * (a^2 + b^2 - a*b)) =
      2 * ((Complex.normSq a - Complex.normSq b)^2 +
           (Complex.normSq a - Complex.normSq (b-a))^2 +
           (Complex.normSq b - Complex.normSq (b-a))^2) := by
  rw [Complex.normSq_mul]
  norm_num [Complex.normSq_apply, sq, Complex.mul_re, Complex.mul_im]
  ring

theorem asymmetry (z : Triad) :
    81 * Complex.normSq (delta z) =
      2 * ((d2 z 0 1 - d2 z 0 2)^2 + (d2 z 0 1 - d2 z 1 2)^2 +
           (d2 z 0 2 - d2 z 1 2)^2) := by
  rw [delta_sides, shape, show z 0 - z 2 - (z 0 - z 1) = z 1 - z 2 by ring]
  rfl

theorem merger (z : Triad) : plus z = minus z ↔ equisided z := by
  rw [split, ← Complex.normSq_eq_zero]
  have a := asymmetry z
  constructor
  · intro h
    rw [h] at a
    have ha := sq_nonneg (d2 z 0 1 - d2 z 0 2)
    have hb := sq_nonneg (d2 z 0 1 - d2 z 1 2)
    have hc := sq_nonneg (d2 z 0 2 - d2 z 1 2)
    constructor <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp <;> linarith
  · rintro ⟨u,v⟩
    rw [← u, ← v] at a
    linarith

theorem unique_origin (z : Triad) :
    (∃! o, optimal z o) ↔ ¬ collapsed z ∧ equisided z := by
  constructor
  · rintro ⟨o,h,uniq⟩
    have d := ((classify z o).mp h).1
    exact ⟨d, (merger z).mp ((uniq _ ((classify z _).mpr ⟨d, Or.inl rfl⟩)).trans
      (uniq _ ((classify z _).mpr ⟨d, Or.inr rfl⟩)).symm)⟩
  · rintro ⟨d,s⟩
    refine ⟨plus z, (classify z _).mpr ⟨d, Or.inl rfl⟩, ?_⟩
    intro o ho
    simpa [← (merger z).mpr s] using ((classify z o).mp ho).2

theorem two_origins (z : Triad) (h : ¬ equisided z) :
    plus z ≠ minus z ∧ ∀ o, optimal z o ↔ o = plus z ∨ o = minus z := by
  have d : ¬ collapsed z := by
    intro c
    apply h
    simp [equisided, d2, ← c.1, ← c.2]
  exact ⟨fun hh => h ((merger z).mp hh), fun o => by simp [classify,d]⟩

theorem entrance_center (o : ℂ) : optimal input o ↔ o = 0 := by
  have hi : 0 < intensity input := by rw [silent.2.2]; norm_num
  have b := (saturation input hi).mp entrance
  have t : Graph.mean input = 0 := by simp [Graph.mean, input_sum]
  have r : offset input = 0 := by
    apply sq_eq_zero_iff.mp
    simp [spread_square, delta, t, b]
  constructor
  · intro h
    simpa [plus, minus, t, r] using ((classify input o).mp h).2
  · rintro rfl
    have v : view input 0 = input := by funext i; simp [view]
    rw [optimal, v]
    exact ⟨hi, entrance⟩

theorem unequal_first : d2 nextG 0 1 < d2 nextG 0 2 := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [d2, Complex.normSq_apply, nextG, gainG, input, hz, ho]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem paper_split (a : Wells 3) (m μ : ℝ) :
    let z := F (paper a m μ) input
    plus z ≠ minus z ∧ ∀ o, optimal z o ↔ o = plus z ∨ o = minus z := by
  dsimp only
  rw [first_step]
  exact two_origins _ fun h => unequal_first.ne h.1

theorem no_origin (z : Triad) :
    (¬ ∃ o, optimal z o) ↔ collapsed z := by
  constructor
  · intro h
    by_contra d
    exact h ⟨plus z, (classify z _).mpr ⟨d, Or.inl rfl⟩⟩
  · rintro h ⟨o,u⟩
    exact ((classify z o).mp u).1 h

theorem midpoint (z : Triad) : (plus z + minus z) / 2 = Graph.mean z := by
  unfold plus minus
  ring

theorem center (z : Triad) :
    optimal z (Graph.mean z) ↔ ¬ collapsed z ∧ equisided z := by
  rw [classify, ← merger, split, ← spread_square, sq_eq_zero_iff]
  unfold plus minus
  constructor
  · rintro ⟨d,h|h⟩
    · exact ⟨d, by linear_combination -h⟩
    · exact ⟨d, by linear_combination h⟩
  · rintro ⟨d,h⟩
    exact ⟨d, Or.inl (by rw [h,add_zero])⟩

def move (z : Triad) (q t : ℂ) : Triad := fun i => q*z i+t

theorem covariance (z : Triad) (o q t : ℂ) (hq : q ≠ 0) :
    optimal (move z q t) (q*o+t) ↔ optimal z o := by
  have c : collapsed (move z q t) ↔ collapsed z := by
    simp [collapsed, move, mul_right_inj' hq]
  have b : bilinear (view (move z q t) (q*o+t)) =
      q^2 * bilinear (view z o) := by
    unfold bilinear move view
    ring
  rw [classify, classify, ← all_roots, ← all_roots, c, b]
  simp [hq]

theorem first_origin_excludes_zero (a : Wells 3) (m μ : ℝ) :
    ¬ optimal (F (paper a m μ) input) 0 := by
  have v : view nextG 0 = nextG := by funext i; simp [view]
  rw [first_step, optimal, v]
  rintro ⟨_,h⟩
  linarith only [h, next_bounds.2]

#print axioms classify
#print axioms paper_split
#print axioms entrance_center
#print axioms covariance
#print axioms first_origin_excludes_zero

end TriOctagon.VesicaOrigins
