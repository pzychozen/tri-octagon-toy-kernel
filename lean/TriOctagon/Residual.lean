module

public import TriOctagon.Increments

/-! Use square summability to pass from phase convergence to a radial fixed
point residual without differentiating the phase or summing the angular error. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Filter Topology

def err (t : ℝ) (x : Tri) (i : Site) := x i - (‖x i‖:ℂ)*rotor t

theorem residual_identity (x : Tri) (t : ℝ) (i : Site) :
    (↑(aligned (radial x) i - radial x i) : ℂ)*rotor t =
     (stage x i-x i) - ((coeff i ‖x i‖:ℂ)-1)*err t x i -
       (err t x (i-1)+err t x (i+1))/60 := by
  rw [stage_eq]
  unfold err aligned radial
  push_cast
  ring

theorem stays {x : Tri} (hx : Admitted x) (n : ℕ) : Admitted (phaseStep^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact phase_invariant ih

theorem coeff_uniform {x : Tri} (hx : Admitted x) (i : Site) :
    ‖(coeff i ‖x i‖:ℂ) - 1‖ ≤ 1 := by
  rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have hp := (coeff_bounds i (amplitude hx i)).1
  have hu := (phaseWells_bounds i).2
  constructor
  · linarith
  · unfold coeff; nlinarith [sq_nonneg ‖x i‖]

theorem residual_limit {x : Tri} {t : ℝ} (hx : Admitted x)
    (h : ∀ i, Tendsto (fun n : ℕ => err t (phaseStep^[n] x) i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => aligned (radial (phaseStep^[n] x)) - radial (phaseStep^[n] x))
      atTop (𝓝 0) := by
  let y (n : ℕ) := phaseStep^[n] x
  apply tendsto_pi_nhds.mpr
  intro i
  have hm : Tendsto (fun n : ℕ => ((coeff i ‖y n i‖ : ℂ)-1) * err t (y n) i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => ‖err t (y n) i‖) (fun n => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp (h i))
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (coeff_uniform (stays hx n) i)
      (norm_nonneg (err t (y n) i))
  have hz : Tendsto (fun n : ℕ =>
      (↑(aligned (radial (y n)) i - radial (y n) i) : ℂ)*rotor t) atTop (𝓝 0) := by
    simp only [residual_identity]
    simpa only [y,sub_zero,add_zero,zero_div] using
      (((increments hx i).sub hm).sub (((h (i-1)).add (h (i+1))).div_const (60 : ℂ)))
  have hn := tendsto_zero_iff_norm_tendsto_zero.mp hz
  change Tendsto (fun n => aligned (radial (y n)) i - radial (y n) i) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_mul,rotor_norm,mul_one,Complex.norm_real] using hn

end TriOctagon.NPC
