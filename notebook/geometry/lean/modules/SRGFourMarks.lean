import TriOctagon.SRGReopening
import Mathlib.Tactic.IntervalCases

/-!
# Four first-height marks with a common horizontal scale

We stipulate the outer offset 1/12. This is a choice of scale. A second
offset 1/200 then specifies a ratio, which singles out step 309.
-/
namespace TriOctagon.SRGFourMarks
open TriOctagon.SRGClosest TriOctagon.SRGShared TriOctagon.SRGHilbert

variable {k u v : ℕ}

set_option maxHeartbeats 2000000 in
/-- No bound on k or v and no assumption of closeness here. -/
theorem candidates (f : u*v = k+1) (lt : u < v)
    (ratio : 50*(v-u) = 3*(k+u+v)) :
    (k=309 ∧ u=10 ∧ v=31) ∨ (k=5939 ∧ u=15 ∧ v=396) := by
  have pos : 0 < u := Nat.pos_of_mul_pos_right (by omega : 0 < u*v)
  have top : u ≤ 15 := by
    by_contra! large
    have h := Nat.mul_le_mul_right v (show 16 ≤ u by omega)
    omega
  interval_cases u <;> omega

theorem closest309 : Closest 309 10 31 := by
  have cut (x y : ℕ) (f : x*y = 310) (h : x ≤ y) : 41 ≤ x+y := by
    have hi : x < 18 := Nat.mul_self_lt_mul_self_iff.mp (by
      have := Nat.mul_le_mul_left x h
      omega)
    interval_cases x <;> omega
  refine ⟨rfl,?_⟩
  intro x y f
  rcases le_total x y with h | h
  · exact cut x y f h
  · rw [Nat.add_comm x y]
    exact cut y x (by rw [Nat.mul_comm]; exact f) h

theorem reject5939 : ¬Closest 5939 15 396 := by
  intro c
  have bad := c.2 66 90 (by decide)
  omega

theorem unique_step (hc : Closest k u v) (lt : u < v) :
    50*(v-u) = 3*(k+u+v) ↔ k=309 := by
  constructor
  · intro e
    rcases candidates hc.1 lt e with ⟨rfl,_,_⟩ | ⟨rfl,rfl,rfl⟩
    · rfl
    · exact (reject5939 hc).elim
  · rintro rfl
    have := hc.unique closest309
    omega

noncomputable def outer (k u v : ℕ) :=
  position (L k (1+u+v+k)) (L k 1)

noncomputable def scaled (k u v : ℕ) (p : ℕ × ℕ) :=
  position p.1 p.2 / (12 * outer k u v)

theorem outer_formula (k u v : ℕ) :
    2*outer k u v = (k:ℝ)*(k+u+v) := by
  unfold outer position L
  push_cast
  ring

theorem inner_formula (k u v : ℕ) :
    2 * position (L k (1+v)) (L k (1+u)) = (k:ℝ)*(v-u : ℝ) := by
  unfold position L
  push_cast
  ring

theorem outer_pos (hk : 1 < k) (u v : ℕ) : 0 < outer k u v := by
  have a : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have b : 0 < (k:ℝ)*(k+u+v) := by positivity
  linarith [outer_formula k u v]

theorem outer_mark (hk : 1 < k) (u v : ℕ) :
    scaled k u v (L k (1+u+v+k), L k 1) = 1/12 := by
  change outer k u v / (12*outer k u v) = 1/12
  rw [div_eq_iff (by have := outer_pos hk u v; positivity)]
  ring

theorem inner_iff (hk : 1 < k) (hc : Closest k u v) (lt : u < v) :
    scaled k u v (L k (1+v), L k (1+u)) = 1/200 ↔ k=309 := by
  change position (L k (1+v)) (L k (1+u)) / (12*outer k u v) = 1/200 ↔ _
  rw [div_eq_iff (by have := outer_pos hk u v; positivity), ← unique_step hc lt]
  have h : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have cast : (50*(v-u) = 3*(k+u+v)) ↔
      (50*(v-u : ℝ) = 3*((k:ℝ)+u+v)) := by
    have j : (↑(v-u : ℕ) : ℝ) = (v-u : ℝ) := Nat.cast_sub lt.le
    rw [← j]
    norm_cast
  rw [cast]
  conv_rhs => rw [← mul_right_inj' (ne_of_gt h)]
  constructor <;> intro e <;> nlinarith only [e,outer_formula k u v,inner_formula k u v]

theorem witness :
    IsLeast {t : ℝ | Shared 309 t} (Real.sqrt (firstSq 309 10 31 : ℝ)) ∧
    (fiber 309 (Real.sqrt (firstSq 309 10 31 : ℝ))).ncard = 4 ∧
    scaled 309 10 31 '' fiber 309 (Real.sqrt (firstSq 309 10 31 : ℝ)) =
      {-(1/12 : ℝ),1/12,-(1/200),1/200} := by
  refine ⟨first_least (by decide) closest309,first_count (by decide) closest309,?_⟩
  rw [first_fiber (by decide) closest309]
  simp only [Set.image_insert_eq,Set.image_singleton]
  norm_num [scaled,outer,position,L]

end TriOctagon.SRGFourMarks
