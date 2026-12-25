module

public import TriOctagon.ABCMetricRows
public import TriOctagon.ABCMetricScan
public import TriOctagon.ABCDynamic

/-! A parameter-dependent contraction for the actual native derivative,
with a single diagonal weight vector in the normalized coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.MetricTest
open BranchPatches FlipArithmetic
open Strip (V M)

def diagonal : V ≃ₗ[ℝ] V where
  toFun v i := v i * width i
  invFun v i := v i / width i
  left_inv _v := funext fun i => mul_div_cancel_right₀ _ (pos i).ne'
  right_inv _v := funext fun i => div_mul_cancel₀ _ (pos i).ne'
  map_add' v w := funext fun i => add_mul (v i) (w i) _
  map_smul' c v := funext fun i => mul_assoc c (v i) _

def stretch : V ≃L[ℝ] V := diagonal.toContinuousLinearEquiv

theorem weighted (T : V →L[ℝ] V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i, ∑ j : I, |T (Pi.single j 1) i| * width j ≤ b * width i) (v : V) :
    ‖stretch.symm (T (stretch v))‖ ≤ b*‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b*‖v‖)).mpr
  intro i
  change ‖T (stretch v) i / width i‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (pos i),div_le_iff₀ (pos i),mul_right_comm]
  have he : stretch v = ∑ j : I, (v j*width j) • (Pi.single j 1 : V) := by
    funext j
    change v j * width j = _
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum,Finset.sum_apply]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg v))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_pos (pos j)]
  have hj : |v j| ≤ ‖v‖ := by simpa using norm_le_pi_norm v j
  rw [mul_comm |v j|,mul_comm _ |T (Pi.single j 1) i|,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hj (mul_nonneg (abs_nonneg _) (pos j).le)

variable {u : U} {μ : ℝ} {x : V} {d : M} {l : ℕ} {L : V →L[ℝ] V}

theorem rate (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hl : l < 128) (ht : μ ∈ interval l) (hm : μ ∈ positive)
    (hx : x ∈ domain (record l)) (hz : residual u μ x = 0)
    (hd : HasFDerivAt (residual u μ) (Strip.derivative d) x)
    (hh : Strip.Held (record l).J scale d)
    (hf : HasFDerivAt (H u μ) L (chart u μ x)) :
    ∃ E : V ≃L[ℝ] V, ∀ v, ‖E.symm (L (E v))‖ ≤ (1-μ/20)*‖v‖ := by
  obtain ⟨C,hC⟩ := dynamic_similarity hu hm.1 (Sweep.regular hl hx) hz hd hf
  let T := C.symm.toContinuousLinearMap.comp (L.comp C.toContinuousLinearMap)
  refine ⟨stretch.trans C,fun v => weighted T (by linarith [hm.2]) ?_ v⟩
  intro i
  have hs (j : I) : T (Pi.single j 1) =
      (Pi.single j 1 : V) + correction u μ x (Strip.derivative d (Pi.single j 1)) := by
    change C.symm (L (C _)) = _
    rw [hC,C.symm_apply_apply]
  simp only [hs,Pi.add_apply]
  exact rows_actual hu fx ht hm hx hh (all_checks l hl) i

end TriOctagon.ABC.MetricTest
