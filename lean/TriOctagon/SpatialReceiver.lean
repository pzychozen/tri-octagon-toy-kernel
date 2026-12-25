module

public import TriOctagon.SpatialJoin

/-! Variable-distance tangent mixing. Define the spatial operator from the
formula for its adjoint, then prove its weak integral representation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.SpatialJoin
open MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace PeriodicExchange
open scoped RealInnerProductSpace

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {μ : Measure S} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


abbrev Vector3 := EuclideanSpace ℝ (Fin 3)
abbrev Four := Pair ℝ Vector3
abbrev Outputs (ν : Measure X) := Lp Four 2 ν

structure Data (S X : Type*) [MeasurableSpace S] [MeasurableSpace X] where
  tangent : S → Vector3
  separation : S × X → ℝ
  gain : ℝ
  δ : ℝ
  δpos : 0 < δ
  gain_nonneg : 0 ≤ gain
  tangent_meas : StronglyMeasurable tangent
  unit : ∀ s, ‖tangent s‖ = 1
  sep_meas : Measurable separation
  clearance : ∀ z, δ ≤ separation z

def project (e : Vector3) (y : Four) : Two := WithLp.toLp 2 (y.fst,⟪e,y.snd⟫)
def embed (e : Vector3) (v : Two) : Four := WithLp.toLp 2 (v.fst,v.snd • e)

theorem project_norm {e : Vector3} (he : ‖e‖ = 1) (y : Four) :
    ‖project e y‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  have hn := norm_inner_le_norm (𝕜:=ℝ) e y.snd
  rw [he,one_mul] at hn
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hn 2)

theorem pairing (e : Vector3) (y : Four) (v : Two) :
    ⟪project e y,v⟫ = ⟪y,embed e v⟫ := by
  change ⟪y.fst,v.fst⟫ + ⟪⟪e,y.snd⟫,v.snd⟫ =
    ⟪y.fst,v.fst⟫ + ⟪y.snd,v.snd • e⟫
  rw [Real.inner_apply,Real.inner_apply,real_inner_smul_right,
    real_inner_comm e y.snd,mul_comm _ v.snd]

namespace Data
variable (g : Data S X)

def weight (ν : Measure X) (z : S × X) := g.gain * Real.sqrt (ν.real univ) / g.separation z
def cap (ν : Measure X) := g.gain * Real.sqrt (ν.real univ) / g.δ

def read (y : Outputs ν) (z : S × X) :=
  g.weight ν z • project (g.tangent z.1) (y z.2)

omit [IsFiniteMeasure ν] in
theorem read_le (y : Outputs ν) (z : S × X) : ‖g.read y z‖ ≤ g.cap ν * ‖y z.2‖ := by
  have hd := g.δpos
  have hs := hd.trans_le (g.clearance z)
  have ha := g.gain_nonneg
  have hn : 0 ≤ g.weight ν z := by unfold weight; positivity
  have hle : g.weight ν z ≤ g.cap ν :=
    div_le_div_of_nonneg_left (by positivity) hd (g.clearance z)
  rw [read,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_mul hle (project_norm (g.unit _) _) (norm_nonneg _) (hn.trans hle)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem read_meas (y : Outputs ν) : AEStronglyMeasurable (g.read y) (μ.prod ν) := by
  have hw : Measurable (g.weight ν) := measurable_const.div g.sep_meas
  have hv : AEStronglyMeasurable (fun z : S × X => y z.2) (μ.prod ν) :=
    (Lp.memLp y).aestronglyMeasurable.comp_snd
  have he : AEStronglyMeasurable (fun z : S × X => g.tangent z.1) (μ.prod ν) :=
    g.tangent_meas.aestronglyMeasurable.comp_fst
  exact hw.aestronglyMeasurable.smul ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp_aestronglyMeasurable
    (((WithLp.continuous_fst 2 ℝ Vector3).comp_aestronglyMeasurable hv).prodMk
      (he.inner ((WithLp.continuous_snd 2 ℝ Vector3).comp_aestronglyMeasurable hv))))

theorem read_mem (y : Outputs ν) : MemLp (g.read y) 2 (μ.prod ν) :=
  (((Lp.memLp y).comp_snd μ).norm.const_smul (g.cap ν)).mono' (g.read_meas y)
    (.of_forall (g.read_le y))

def lift : Outputs ν →ₗ[ℝ] Lines μ ν where
  toFun y := (g.read_mem y).toLp _
  map_add' y v := by
    apply Lp.ext
    filter_upwards [(g.read_mem (μ:=μ) (y+v)).coeFn_toLp,
      (g.read_mem (μ:=μ) y).coeFn_toLp,(g.read_mem (μ:=μ) v).coeFn_toLp,
      quasiMeasurePreserving_snd.ae (Lp.coeFn_add y v),
      Lp.coeFn_add ((g.read_mem (μ:=μ) y).toLp _) ((g.read_mem v).toLp _)]
      with z ha hy hv hb hc
    rw [ha,hc,Pi.add_apply,hy,hv,read,read,read,hb,Pi.add_apply,← smul_add]
    simp only [project,WithLp.add_fst,WithLp.add_snd,inner_add_right]
    rfl
  map_smul' c y := by
    apply Lp.ext
    filter_upwards [(g.read_mem (μ:=μ) (c • y)).coeFn_toLp,(g.read_mem (μ:=μ) y).coeFn_toLp,
      quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c y),
      Lp.coeFn_smul c ((g.read_mem (μ:=μ) y).toLp _)] with z ha hy hb hc
    rw [ha,RingHom.id_apply,hc,Pi.smul_apply,hy,read,read,hb,Pi.smul_apply,smul_comm c]
    simp only [project,WithLp.smul_fst,WithLp.smul_snd,real_inner_smul_right]
    rfl

theorem lift_ae (y : Outputs ν) :
    ∀ᵐ z ∂μ.prod ν, (g.lift (μ:=μ)) y z = g.read y z :=
  (g.read_mem (μ:=μ) y).coeFn_toLp

theorem lift_norm (y : Outputs ν) :
    ‖(g.lift (μ:=μ)) y‖ ≤ g.cap ν * Real.sqrt (μ.real univ) * ‖y‖ := by
  have ha := g.gain_nonneg
  have hd := g.δpos
  have hn : 0 ≤ g.cap ν := by unfold cap; positivity
  have hi := ((DoubleIntegral.int_sq y).comp_snd μ).const_mul ((g.cap ν)^2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [DoubleIntegral.sq]
  apply (integral_mono_ae (DoubleIntegral.int_sq _) hi ?_).trans_eq
  · rw [integral_prod_symm _ hi,mul_pow,mul_pow,Real.sq_sqrt (by positivity),DoubleIntegral.sq]
    simp only [integral_const,smul_eq_mul,integral_const_mul]
    ring
  · filter_upwards [g.lift_ae (μ:=μ) y] with z hz
    rw [hz,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (g.read_le y z) 2

def C (μ : Measure S) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν] :
    Lines μ ν →L[ℝ] Outputs ν :=
  ((g.lift (μ:=μ)).mkContinuous _ (g.lift_norm (μ:=μ))).adjoint

theorem adjoint_ae (y : Outputs ν) : ∀ᵐ z ∂μ.prod ν,
    (g.C μ ν).adjoint y z = g.weight ν z • project (g.tangent z.1) (y z.2) := by
  rw [C,ContinuousLinearMap.adjoint_adjoint]
  exact g.lift_ae y

theorem weak_formula (y : Outputs ν) (v : Lines μ ν) :
    ⟪y,g.C μ ν v⟫ = ∫ z, g.weight ν z * ⟪y z.2,embed (g.tangent z.1) (v z)⟫ ∂μ.prod ν := by
  rw [← ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [g.adjoint_ae (μ:=μ) y] with z hz
  rw [hz,real_inner_smul_left,pairing]

end Data
end TriOctagon.Driven.SpatialJoin
