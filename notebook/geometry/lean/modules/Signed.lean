import Origins
import Threshold

/-! The signed axial readout resolves the two maximizers. -/
noncomputable section
namespace TriOctagon.VesicaSigned
open Readouts VesicaOrigins Native Compare309

theorem invariant (z : Triad) (o : ℂ) : gamma (view z o) = gamma z := by
  simp [gamma,cA,cB,cC,area,view]
  ring

theorem inertia (z : Triad) (d : ℂ) :
    intensity (view z (Graph.mean z+d)) =
    intensity (view z (Graph.mean z)) + 3 * Complex.normSq d := by
  simp [intensity,Complex.normSq_apply,view,Graph.mean,Graph.total]
  ring

theorem odd (z : Triad) (d : ℂ) :
    wx (view z (Graph.mean z+d)) = -wx (view z (Graph.mean z-d)) ∧
    wy (view z (Graph.mean z+d)) = -wy (view z (Graph.mean z-d)) := by
  constructor <;> simp [wx,wy,cA,cB,cC,area,view,Graph.mean,Graph.total] <;> ring

theorem centered (z : Triad) : axialSq (view z (Graph.mean z)) = 0 := by
  obtain ⟨x,y⟩ := odd z 0
  simp only [add_zero,sub_zero] at x y
  unfold axialSq
  rw [show wx (view z (Graph.mean z)) = 0 by linarith,
      show wy (view z (Graph.mean z)) = 0 by linarith]
  norm_num

theorem same_power (z : Triad) :
    intensity (view z (plus z)) = intensity (view z (minus z)) := by
  rw [plus,minus,sub_eq_add_neg, inertia,inertia]
  simp

theorem spacing (z : Triad) :
    16 * axialSq (view z (plus z)) =
      9 * intensity (view z (plus z)) * Complex.normSq (plus z - minus z) := by
  have b : bilinear (view z (Graph.mean z)) = -3 * offset z ^ 2 := by
    rw [complete,spread_square]; ring
  have a := intensity_split (view z (Graph.mean z))
  rw [centered, invariant, b, map_mul, map_pow] at a
  have h := intensity_split (view z (plus z))
  rw [invariant, (all_roots _ _).mpr (Or.inl rfl), map_zero] at h
  have s : plus z - minus z = 2 * offset z := by unfold plus minus; ring
  rw [s, map_mul]
  norm_num at a ⊢
  unfold plus at h ⊢
  rw [inertia] at h ⊢
  linear_combination 6*a - 6*h

theorem distinguished (z : Triad) (h : ¬ collapsed z) :
    (wx (view z (plus z)), wy (view z (plus z))) =
    (wx (view z (minus z)), wy (view z (minus z))) ↔ plus z = minus z := by
  refine ⟨fun he => ?_,fun e => by rw [e]⟩
  obtain ⟨a,b⟩ := Prod.mk.inj he
  obtain ⟨p,q⟩ := odd z (offset z)
  change wx (view z (plus z)) = -wx (view z (minus z)) at p
  change wy (view z (plus z)) = -wy (view z (minus z)) at q
  have w := spacing z
  rw [axialSq,show wx (view z (plus z)) = 0 by linarith,
    show wy (view z (plus z)) = 0 by linarith] at w
  have v := positive z h (plus z)
  apply sub_eq_zero.mp
  apply Complex.normSq_eq_zero.mp
  apply (mul_eq_zero.mp (show 9 * intensity (view z (plus z)) *
    Complex.normSq (plus z - minus z) = 0 by linarith only [w])).resolve_left
  positivity

theorem matches309 (z : Triad) (hz : ¬ collapsed z) (o : ℂ)
    (g l : ℝ) (w : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    Fits 309 10 31 (1/20) g l w (view z o) h ↔ o = plus z ∨ o = minus z := by
  rw [Threshold309.boundary (by decide) SRGFourMarks.closest309 (by decide) rfl
      g l w h hh _ (positive z hz o), all_roots]

end TriOctagon.VesicaSigned
