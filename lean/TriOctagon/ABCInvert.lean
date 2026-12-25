module

public import TriOctagon.ABCOnset

/-! Global affine injectivity of the limiting ABC equation.
The radial block excludes multiplier 1 and the last two columns are
nonzero multiples of the orthonormal critical and transverse directions. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic
open Strip (V)

variable {u : U}

theorem radial_injective (hu : Host u) {x y : V}
    (he : limiting u x = limiting u y) : realPart x = realPart y := by
  have hr (i : Site) : radial u x i = radial u y i := by
    rcases (by decide : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
  let v := realPart x - realPart y
  have hv (i : Site) : FlipJet.radialMap u v i = 1 * v i := by
    have hi := hr i
    simp only [v,radial,FlipJet.radialMap,FlipJet.sumR,Pi.sub_apply] at hi ⊢
    linear_combination hi
  by_contra h
  have hn : v ≠ 0 := sub_ne_zero.mpr h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hp : 0 < v 0^2 + v 1^2 + v 2^2 := by
    have ha : 0 < v i ^ 2 := sq_pos_of_ne_zero hi
    rcases (by decide : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
      linarith only [ha,sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]
  have hb := (FlipJet.radial_spectrum hu hp hv).2
  norm_num at hb

theorem limiting_injective (hu : Host u) : Function.Injective (limiting u) := by
  intro x y he
  have hr := radial_injective hu he
  have hs (b : Bool) : source u x b = source u y b := by rw [source,source,hr]
  have h₃ := congrFun he 3
  have h₄ := congrFun he 4
  norm_num [limiting,hs] at h₃ h₄
  have hq := (FlipJet.eigensystem hu).1
  have hY : unscale x 3 = unscale y 3 := by
    apply mul_left_cancel₀ (gains hu).2.ne'
    linear_combination -val u FlipJet.q₂*h₃ + val u FlipJet.q₁*h₄ -
      gap u*(unscale x 3 - unscale y 3)*hq
  have hν : unscale x 4 = unscale y 4 := by
    apply mul_left_cancel₀ (gains hu).1.ne'
    linear_combination -val u FlipJet.q₁*h₃ - val u FlipJet.q₂*h₄ -
      slope u*(unscale x 4 - unscale y 4)*hq
  have hu' (i : Site) : unscale x (StripGraph.coord i) = unscale y (StripGraph.coord i) :=
    congrFun hr i
  funext i
  apply mul_right_cancel₀ (units_pos i).ne'
  change unscale x i = unscale y i
  fin_cases i
  · exact hu' 0
  · have H := hu' 1
    rw [show StripGraph.coord 1 = 1 by decide] at H
    exact H
  · have H := hu' 2
    rw [show StripGraph.coord 2 = 2 by decide] at H
    exact H
  · exact hY
  · exact hν

theorem radial_affine (u : U) (x y : V) (t : ℝ) (i : Site) :
    radial u (x + t • y) i = radial u x i + t * (radial u (x+y) i - radial u x i) := by
  simp only [radial,FlipJet.radialMap,FlipJet.sumR,realPart,unscale,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem source_affine (u : U) (x y : V) (t : ℝ) (b : Bool) :
    source u (x + t • y) b = source u x b + t * (source u (x+y) b - source u x b) := by
  unfold source
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Finset.mul_sum,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [realPart,unscale,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem limiting_affine (u : U) (x y : V) (t : ℝ) :
    limiting u (x + t • y) = limiting u x + t • (limiting u (x+y) - limiting u x) := by
  funext i
  fin_cases i
  · exact radial_affine u x y t 0
  · exact radial_affine u x y t 1
  · exact radial_affine u x y t 2
  · norm_num [limiting,source_affine,unscale]
    ring
  · norm_num [limiting,source_affine,unscale]
    ring

end TriOctagon.ABC
