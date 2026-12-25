module

public import TriOctagon.PhaseScaleVector

/-! Positive physical seeds give nonvanishing chirality and convergence of its Euclidean unit vector. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric

def direction (v : Vec) := (Real.sqrt (dot v v))⁻¹ • v

theorem dot_pos {v : Vec} (hp : 1 ≤ dot v (perp φ)) : 0 < dot v v := by
  unfold dot at hp ⊢
  by_contra! hh
  have hv : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
    have h0 := sq_nonneg (v 0)
    have h1 := sq_nonneg (v 1)
    have h2 := sq_nonneg (v 2)
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  norm_num [hv.1,hv.2.1,hv.2.2] at hp

theorem direction_unit {v : Vec} (hp : 0 < dot v v) :
    dot (direction v) (direction v) = 1 := by
  have h : dot (direction v) (direction v) = (Real.sqrt (dot v v)^2)⁻¹ * dot v v := by
    rw [← inv_pow]
    simp only [dot,direction,Pi.smul_apply,smul_eq_mul]
    ring
  rw [h,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem direction_scaled {a : ℝ} (hp : 0 < a) (v : Vec) :
    direction (a • v) = direction v := by
  have he : dot (a • v) (a • v) = a^2*dot v v := by
    simp only [dot,Pi.smul_apply,smul_eq_mul]; ring
  rw [direction,he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  rfl

theorem Tube.direction_limit (T : Tube g ε φ) {t z : ℝ}
    (hw : ((t:ℂ),(z:ℂ)) ∈ T.domain) (ht : 0 < t) (hb : 0 < (1-3*g)*(1-9*z)) :
    (∀ n, chirality (run g ε φ n t z) ≠ 0) ∧
    ∃ v : Vec, sum v = 0 ∧ dot v v = 1 ∧
      Tendsto (fun n => direction (chirality (run g ε φ n t z))) atTop (𝓝 v) := by
  constructor
  · intro n
    rw [T.factored_path hw ht.ne' n]
    refine smul_ne_zero (mul_pos (pow_pos hb n) ht).ne' ?_
    have he := (T.valid _ (T.stays hw n)).2.2.2.2.1
    rw [← dot_project] at he
    intro h
    norm_num [h,dot] at he
  · obtain ⟨v,hv,h1,h2⟩ := T.converges hw
    have hp := dot_pos h1
    refine ⟨direction v,?_,direction_unit hp,?_⟩
    · simp only [direction,sum,Pi.smul_apply,smul_eq_mul,← mul_add]
      rw [show v 0 + v 1 + v 2 = 0 from hv,mul_zero]
    · have hc : ContinuousAt direction v := by
        have hh := (Real.sqrt_pos.mpr hp).ne'
        unfold direction
        exact (((show Continuous (fun u : Vec => dot u u) by unfold dot; fun_prop).sqrt.continuousAt).inv₀ hh).smul continuousAt_id
      exact (hc.tendsto.comp h2).congr' (Eventually.of_forall fun n => by
        simp only [Function.comp_apply]
        rw [T.factored_path hw ht.ne' n,direction_scaled (mul_pos (pow_pos hb n) ht)])

end TriOctagon.PhaseScale
