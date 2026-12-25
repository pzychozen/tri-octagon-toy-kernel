module

public import TriOctagon.NewtonFlux
public import TriOctagon.NewtonMass

/-! # Removing the scalar inverse hypothesis in the static field equations. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonProof
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields RadialSource Real Set
open scoped ContDiff

theorem scaled_source {t : ℝ} (ht : 0 < t) (v : V) :
    t^3 * source t (t • v) = Q v := by
  have h : den t (t • v) = t * √(1 + magnitude v^2) := by
    apply (sq_eq_sq₀ (den_pos ht _).le (by positivity)).mp
    rw [den_sq,mul_pow,Real.sq_sqrt (by positivity),radius_sq]
    simp only [dot,Pi.smul_apply,smul_eq_mul]
    ring
  rw [source,h,Q,weight]
  have hp : 0 < √(1+magnitude v^2) := by positivity
  field_simp

theorem rescale (f : Scalar) {t : ℝ} (ht : 0 < t) (x : V) :
    (∫ u, f u * source t (x-u)) = ∫ v, f (x-t • v) * Q v := by
  let g (v : V) := f (x-v) * source t v
  have h : (∫ u, f u * source t (x-u)) = ∫ v, g v := by
    rw [← integral_sub_left_eq_self g volume x]
    simp only [g,sub_sub_cancel]
  have hs := Measure.integral_comp_smul_of_nonneg volume g t (hR:=ht.le)
  rw [show Module.finrank ℝ V = 3 by simp [V],smul_eq_mul] at hs
  rw [h,show (∫ v, g v) = t^3 * (∫ v, g (t • v)) by rw [hs]; field_simp,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [← scaled_source ht v]
  unfold g
  ring

theorem source_limit {f : Scalar} (hf : cloud f) (x : V) :
    Tendsto (fun t => ∫ u, f u * source t (x-u)) (𝓝[>] 0) (𝓝 (4*π*f x)) := by
  obtain ⟨C,hC⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
  let F (t : ℝ) (v : V) := f (x-t • v) * Q v
  have h : Tendsto (fun t => ∫ v, F t v) (𝓝[>] (0:ℝ)) (𝓝 (∫ v, f x * Q v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => C * ‖Q v‖)
      ?_ ?_ (Q_mass.1.norm.const_mul C) ?_
    · filter_upwards with t
      exact (hf.1.continuous.comp (show Continuous (fun v : V => x-t • v) by fun_prop)
        ).aestronglyMeasurable.mul Q_mass.1.aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with v
      unfold F
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · filter_upwards with v
      have hc : Continuous (fun t : ℝ => f (x-t • v) * Q v) :=
        (hf.1.continuous.comp (show Continuous (fun t : ℝ => x-t • v) by fun_prop)).mul
          continuous_const
      simpa [F] using (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  rw [integral_const_mul,Q_mass.2,mul_comm] at h
  exact h.congr' (eventually_mem_nhdsWithin.mono (fun _ ht => (rescale f ht x).symm))

theorem potential_limit {f : Scalar} (hf : cloud f) (x : V) :
    Tendsto (fun t => ∫ u, f u * soft t (x-u)) (𝓝[>] 0) (𝓝 (N f x)) := by
  have hne : ∀ᵐ u : V, u ≠ x := compl_mem_ae_iff.mpr (measure_singleton (μ:=volume) x)
  have hp (u : V) (hu : u ≠ x) := (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu))).trans_le
    (sup_le (x-u))
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖f u * RadialMean.K (x-u)‖)
    ?_ ?_ (existsIntegral f hf x).norm ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hf.1.continuous.mul ((soft_cont ht).comp
      (show Continuous (fun u : V => x-u) by fun_prop))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hne] with u hu
    rw [norm_mul,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [soft,RadialMean.K,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr (den_pos ht _)),abs_of_pos (one_div_pos.mpr (hp u hu))]
    exact one_div_le_one_div_of_le (hp u hu) (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · filter_upwards [hne] with u hu
    have hd : Continuous (fun t => den t (x-u)) := by unfold den; fun_prop
    have hz : den 0 (x-u) = magnitude (x-u) := by simp [den,magnitude]
    have hc := (continuousAt_const (y:=f u)).mul
      ((continuousAt_const (y:=(1:ℝ))).div (hd.continuousAt (x:=0)) (by rw [hz]; exact (hp u hu).ne'))
    change ContinuousAt (fun t => f u * soft t (x-u)) 0 at hc
    simpa only [soft,RadialMean.K,hz] using (hc.continuousWithinAt (s:=Ioi 0)).tendsto

theorem poisson {f : Scalar} (hf : cloud f) (x : V) :
    lap (N f) x = -(4*π)*f x := by
  rw [lap_move hf,neg_mul]
  exact tendsto_nhds_unique (potential_limit (lap_cloud hf) x)
    ((source_limit hf x).neg.congr' (eventually_mem_nhdsWithin.mono (fun _ ht =>
      (green hf ht x).symm)))

theorem scalarInverse : ScalarInverse :=
  ⟨existsIntegral,smooth,fun _ h => poisson h,derivative⟩

end TriOctagon.NewtonProof
