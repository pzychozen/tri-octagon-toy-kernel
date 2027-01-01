import TriOctagon.Native
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
open TriOctagon.Native Metric
open scoped NNReal ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Beat

def cubic (z : ℂ) := z * conj z * z

theorem cubic_ball {z : ℂ} (h : ‖z‖ ≤ 1) : ‖cubic z‖ ≤ 1 := by
  rw [cubic, norm_mul, norm_mul, Complex.norm_conj]
  have q := mul_le_mul h h (norm_nonneg _) (by norm_num)
  simpa using mul_le_mul q h (norm_nonneg _) (by norm_num)

theorem cubic_lip {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖cubic x - cubic y‖ ≤ 3*‖x-y‖ := by
  have app (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v*w‖ ≤ ‖w‖ := by
    simp only [norm_mul]
    have z := mul_le_mul hu hv (norm_nonneg _) zero_le_one
    simpa using mul_le_mul_of_nonneg_right z (norm_nonneg w)
  have a := app x (conj x) (x-y) hx (by simpa using hx)
  have b := app x y (conj (x-y)) hx hy
  rw [Complex.norm_conj] at b
  have c := app (conj y) y (x-y) (by simpa using hy) hy
  rw [show cubic x - cubic y = x*conj x*(x-y) + x*y*conj (x-y) + conj y*y*(x-y) by
    simp only [cubic, map_sub];ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith

def inverseStep (k : Wells 3) (v x : State 3) : State 3 :=
  fun i => (20*v i - 4*(x (i-1)+x (i+1))+cubic (x i)) / (↑(12+k i : ℝ) : ℂ)

theorem inverse_iff (k : Wells 3) (v x : State 3) (h : ∀ i, 1 ≤ k i) :
    Function.IsFixedPt (inverseStep k v) x ↔ pre (1/20) (1/5) k x = v := by
  unfold Function.IsFixedPt
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  have n : (↑(12+k i : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (12+k i : ℝ) ≠ 0 by linarith [h i])
  simp only [inverseStep, pre, lap, cubic, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [div_eq_iff n]
  push_cast
  constructor
  · intro e
    linear_combination -(1/20)*e
  · intro e
    linear_combination (-20)*e

theorem inverse_maps (k : Wells 3) (v : State 3) (hk : ∀ i, 1 ≤ k i) (hv : ‖v‖ ≤ 1/5) :
    Set.MapsTo (inverseStep k v) (closedBall 0 1) (closedBall 0 1) := by
  intro x hx
  simp only [mem_closedBall, dist_zero_right] at hx ⊢
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_
  intro i
  have ht : ∀ j, ‖x j‖ ≤ 1 := fun j => (norm_le_pi_norm x j).trans hx
  have p : 0 < 12+k i := by linarith [hk i]
  rw [inverseStep, norm_div, Complex.norm_of_nonneg p.le, div_le_iff₀ p]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) (cubic_ball (ht i))).trans
  rw [norm_mul, norm_mul]
  norm_num
  linarith [(norm_add_le _ _).trans (add_le_add (ht (i-1)) (ht (i+1))),
    (norm_le_pi_norm v i).trans hv, hk i]

theorem inverse_lip (k : Wells 3) (v x y : State 3) (hk : ∀ i, 1 ≤ k i)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖inverseStep k v x - inverseStep k v y‖ ≤ (11/13)*‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  have hxy : ∀ j, ‖x j-y j‖ ≤ ‖x-y‖ := fun j => norm_le_pi_norm (x-y) j
  have h := cubic_lip ((norm_le_pi_norm x i).trans hx) ((norm_le_pi_norm y i).trans hy)
  have p : 0 < 12+k i := by linarith [hk i]
  rw [Pi.sub_apply, inverseStep, inverseStep, ← sub_div, norm_div, Complex.norm_of_nonneg p.le,
      div_le_iff₀ p]
  rw [show (20*v i - 4*(x (i-1)+x (i+1))+cubic (x i)) -
           (20*v i - 4*(y (i-1)+y (i+1))+cubic (y i)) =
           (cubic (x i)-cubic (y i)) - 4*((x (i-1)-y (i-1))+(x (i+1)-y (i+1))) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  norm_num
  have m := (norm_add_le _ _).trans (add_le_add (hxy (i-1)) (hxy (i+1)))
  have u := mul_le_mul_of_nonneg_left (hk i) (norm_nonneg (x-y))
  linarith only [h, hxy i, m, u]

theorem prepare (k : Wells 3) (v : State 3) (hk : ∀ i, 1 ≤ k i) (hv : ‖v‖ ≤ 1/5) :
    ∃! x : State 3, ‖x‖ ≤ 1 ∧ pre (1/20) (1/5) k x = v := by
  have maps := inverse_maps k v hk hv
  have contract : ContractingWith (11/13 : ℝ≥0) (maps.restrict _ _ _) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    change dist (inverseStep k v x.val) (inverseStep k v y.val) ≤
      ((↑(11/13 : ℝ≥0) : ℝ) * dist x.val y.val)
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact inverse_lip k v x.val y.val hk (by simpa only [mem_closedBall, dist_zero_right] using x.property)
      (by simpa only [mem_closedBall, dist_zero_right] using y.property)
  obtain ⟨z,hz,fz,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    maps contract (show (0 : State 3) ∈ closedBall 0 1 by simp) (edist_ne_top _ _)
  refine ⟨z, ⟨by simpa using hz,(inverse_iff k v z hk).mp fz⟩, ?_⟩
  rintro y ⟨hy,r⟩
  have h := (inverse_iff k v y hk).mpr r
  have d := inverse_lip k v z y hk (by simpa using hz) hy
  rw [fz.eq,h.eq] at d
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-y)] : ‖z-y‖ = 0))).symm

end Beat
