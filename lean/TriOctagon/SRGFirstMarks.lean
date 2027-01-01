module

public import TriOctagon.SRGShared

/-!
# The marks at the first shared height for step eight

The geometric bound determines the fibre via its endpoints. The old
classification is used only in the separate comparison at the end.
-/

@[expose] public section
namespace TriOctagon.SRGFirstMarks
open TriOctagon.SRGShared TriOctagon.SRGHilbert

theorem at_step_eight : bound 8 = 33 := by
  have eq : Real.sqrt (9 : ℝ) = 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  norm_num [bound,eq]

theorem marks_iff (a b : ℕ) : (a,b) ∈ fiber 8 33 ↔
    (a = 9 ∧ b = 121) ∨ (a = 33 ∧ b = 33) ∨ (a = 121 ∧ b = 9) := by
  have n : Nonunit 8 9 := ⟨by decide,1,rfl⟩
  have p : Nonunit 8 33 := ⟨by decide,4,rfl⟩
  have q : Nonunit 8 121 := ⟨by decide,15,rfl⟩
  have one : (9,121) ∈ fiber 8 33 := (fiber_nat 8 33 _ _).2 ⟨n,q,rfl⟩
  have two : (33,33) ∈ fiber 8 33 := (fiber_nat 8 33 _ _).2 ⟨p,p,rfl⟩
  constructor
  · intro h
    have eq := ((fiber_nat 8 33 a b).1 h).2.2
    by_cases small : a+b < 9+121
    · have e := ((bound_cases h one small).2 at_step_eight.symm).1
      unfold radius at e
      have e' : (a:ℝ)+b = 66 := by linarith
      have nat : a+b = 66 := by exact_mod_cast e'
      have ab := ((bound_cases h one small).2 at_step_eight.symm).2.2.1
      omega
    · have e := ((bound_cases two h (by omega)).2 at_step_eight.symm).2.2.2
      rcases e with rfl|rfl <;> norm_num at eq <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact one
    · exact two
    · exact (fiber_nat 8 33 _ _).2 ⟨q,n,rfl⟩

theorem full_fiber : fiber 8 33 = {(9,121),(33,33),(121,9)} := by
  ext ⟨a,b⟩
  simp only [marks_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]

theorem finite_fiber : (fiber 8 33).Finite := by
  rw [full_fiber]
  exact (Set.finite_singleton _).insert _ |>.insert _

theorem three_marks : (fiber 8 33).ncard = 3 :=
  Set.ncard_eq_three.mpr ⟨_,_,_,by decide,by decide,by decide,full_fiber⟩

noncomputable def plot (p : ℕ × ℕ) := (radius p.1 p.2, position p.1 p.2)

theorem radius_position : plot '' (fiber 8 33) = {(65,-56),(33,0),(65,56)} := by
  rw [full_fiber,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  norm_num [plot,radius,position]

theorem same_stop :
    IsLeast {h : ℝ | Shared 8 h} 33 ∧ IsLeast {h : ℝ | (fiber 8 h).ncard = 3} 33 := by
  refine ⟨eight_least,?_⟩
  simp_rw [fiber_eight]
  exact height_33_is_least

/-- A height sensor has trivial exchange action, so it cannot label two
rims equivariantly if exchange of the rims has no fixed point. -/
theorem no_rim_label {α : Type*} (flip : α → α) (moves : ∀ x, flip x ≠ x)
    (k : ℕ) (hk : 1 < k) :
    ¬ ∃ f : ℝ → α, ∀ a b : ℕ, Nonunit k a → Nonunit k b → a ≠ b →
      f (Real.sqrt (↑(b*a : ℕ))) = flip (f (Real.sqrt (↑(a*b : ℕ)))) := by
  rintro ⟨f,ex⟩
  have h := ex (1+k) (1+k*2) ⟨by omega,1,by simp⟩ ⟨by omega,2,rfl⟩ (by omega)
  rw [Nat.mul_comm (1+k*2)] at h
  exact moves _ h.symm

end TriOctagon.SRGFirstMarks
