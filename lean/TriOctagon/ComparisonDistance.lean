module

public import TriOctagon.HistoryContrast

/-! HISTORY §7, (14). Common phase alignment of two raw complex triads.
Use the Euclidean norm on all six real coordinates, never the function
space supremum norm. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Comparison
open Historical Symmetry Coherence Readouts
open scoped ComplexConjugate

def inner (x y : Tri) : ℂ :=
  conj (x 0)*y 0 + conj (x 1)*y 1 + conj (x 2)*y 2

def cost (x y : Tri) (c : ℂ) : ℝ :=
  ‖c*x 0-y 0‖^2 + ‖c*x 1-y 1‖^2 + ‖c*x 2-y 2‖^2

def best (x y : Tri) := intensity x + intensity y - 2*‖inner x y‖
def aligned (x y : Tri) := Real.sqrt (best x y)
def rotor (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
def choice (x y : Tri) := rotor (inner x y).arg

variable (x y : Tri) {c : ℂ}

theorem unit_rotor (t : ℝ) : ‖rotor t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem unit_choice : ‖choice x y‖ = 1 := unit_rotor _

theorem kernel_cost (u v : ℂ) :
    ‖u-v‖^2 = ‖u‖^2 + ‖v‖^2 - 2*(conj u*v).re := by
  simp [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem expansion (hc : ‖c‖ = 1) :
    cost x y c = intensity x + intensity y - 2*(conj c*inner x y).re := by
  simp only [cost,kernel_cost,norm_mul,hc,one_mul,map_mul,mul_assoc,
    intensity,Complex.normSq_eq_norm_sq,inner,mul_add,Complex.add_re]
  ring

/-- The full penalty curve, including the flat case of zero overlap. -/
theorem excess (hc : ‖c‖ = 1) :
    cost x y c = best x y + ‖inner x y‖*‖c-choice x y‖^2 := by
  have h : (conj c*inner x y).re = ‖inner x y‖*(conj c*choice x y).re := by
    have he : conj c*inner x y = (‖inner x y‖:ℂ)*(conj c*choice x y) := by
      rw [mul_left_comm,choice,rotor,Complex.norm_mul_exp_arg_mul_I]
    rw [he,Complex.re_ofReal_mul]
  rw [expansion x y hc,h,kernel_cost c (choice x y),hc,unit_choice,best]
  ring

theorem optimum : cost x y (choice x y) = best x y := by
  simp [excess x y (unit_choice x y)]

theorem optimizer_iff (hc : ‖c‖ = 1) :
    cost x y c = best x y ↔ inner x y = 0 ∨ c = choice x y := by
  rw [excess x y hc]
  simp [mul_eq_zero,sub_eq_zero]

theorem best_le (hc : ‖c‖ = 1) : best x y ≤ cost x y c := by
  rw [excess x y hc]
  exact le_add_of_nonneg_right (by positivity)

theorem best_nonneg : 0 ≤ best x y := by
  rw [← optimum,cost]
  positivity

theorem minimum :
    IsLeast (Set.range fun t : ℝ => Real.sqrt (cost x y (rotor t))) (aligned x y) := by
  refine ⟨⟨(inner x y).arg,congrArg Real.sqrt (optimum x y)⟩,?_⟩
  rintro _ ⟨t,rfl⟩
  exact Real.sqrt_le_sqrt (best_le x y (unit_rotor t))

theorem saved_square :
    cost x y 1 - aligned x y ^ 2 = 2*(‖inner x y‖ - (inner x y).re) := by
  rw [aligned,Real.sq_sqrt (best_nonneg x y),expansion x y norm_one,map_one,one_mul,best]
  ring

theorem cost_zero (c : ℂ) : cost x y c = 0 ↔ y = rotate c x := by
  constructor
  · intro h
    unfold cost at h
    have hn (a b : ℂ) (he : ‖a-b‖^2 ≤ 0) : b = a :=
      (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))))).symm
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;> unfold rotate <;> apply hn <;>
      linarith [sq_nonneg ‖c*x 0-y 0‖,sq_nonneg ‖c*x 1-y 1‖,sq_nonneg ‖c*x 2-y 2‖]
  · rintro rfl
    simp [cost,rotate]

/-- This criterion includes zero states and needs no regularity assumption
on the next native update. -/
theorem aligned_zero : aligned x y = 0 ↔ raw y = raw x := by
  rw [aligned,Real.sqrt_eq_zero (best_nonneg x y)]
  constructor
  · intro h
    rw [(cost_zero x y _).mp ((optimum x y).trans h)]
    exact raw_rotate _ (unit_choice x y)
  · intro h
    by_cases hx : x = 0
    · subst x
      rw [raw_zero_iff.mp h]
      simp [best,inner,intensity]
    obtain ⟨u,⟨hu,he⟩,_⟩ := (raw_iff hx).mp h
    exact le_antisymm ((best_le x y hu).trans_eq ((cost_zero x y u).mpr he)) (best_nonneg x y)

theorem amplitude_floor :
    (‖x 0‖-‖y 0‖)^2 + (‖x 1‖-‖y 1‖)^2 + (‖x 2‖-‖y 2‖)^2 ≤ aligned x y ^ 2 := by
  rw [aligned,Real.sq_sqrt (best_nonneg x y),← optimum,cost]
  have h (j : Site) : (‖x j‖ - ‖y j‖)^2 ≤ ‖choice x y * x j - y j‖^2 := by
    have h₀ := abs_norm_sub_norm_le (choice x y * x j) (y j)
    rw [norm_mul,unit_choice,one_mul] at h₀
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact h₀)
  exact add_le_add (add_le_add (h 0) (h 1)) (h 2)

end TriOctagon.Comparison
