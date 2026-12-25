module

public import TriOctagon.TimeChart

/-! The near spatial map duplicates a pair of L² fields over the labels
with the exact mass normalization. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.SpatialJoin
open MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace PeriodicExchange
open scoped RealInnerProductSpace

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
  {μ : Measure S} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


abbrev Couple (μ : Measure S) := Pair (Lp ℝ 2 μ) (Lp ℝ 2 μ)
abbrev Lines (μ : Measure S) (ν : Measure X) := Lp Two 2 (μ.prod ν)
def atPoint (q : Couple μ) (s : S) : Two := WithLp.toLp 2 (q.fst s,q.snd s)

omit [IsFiniteMeasure μ] in
theorem atPoint_sq (q : Couple μ) (s : S) : ‖atPoint q s‖^2 = ‖q.fst s‖^2 + ‖q.snd s‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

omit [IsFiniteMeasure μ] in
theorem atPoint_mem (q : Couple μ) : MemLp (atPoint q) 2 μ := by
  have hm : AEStronglyMeasurable (atPoint q) μ :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp_aestronglyMeasurable
      ((Lp.memLp q.fst).aestronglyMeasurable.prodMk (Lp.memLp q.snd).aestronglyMeasurable)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simp only [atPoint_sq]
  exact (DoubleIntegral.int_sq _).add (DoubleIntegral.int_sq _)

def duplicate (ν : Measure X) [IsFiniteMeasure ν] (q : Couple μ) : Lines μ ν :=
  (((atPoint_mem q).comp_fst ν).const_smul (Real.sqrt (ν.real univ))⁻¹).toLp _

omit [IsFiniteMeasure μ] in
theorem dup_ae (ν : Measure X) [IsFiniteMeasure ν] (q : Couple μ) :
    ∀ᵐ z ∂μ.prod ν, duplicate ν q z = (Real.sqrt (ν.real univ))⁻¹ • atPoint q z.1 :=
  (((atPoint_mem q).comp_fst ν).const_smul (Real.sqrt (ν.real univ))⁻¹).coeFn_toLp

theorem dup_norm (hm : 0 < ν.real univ) (q : Couple μ) : ‖duplicate ν q‖ = ‖q‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [DoubleIntegral.sq,WithLp.prod_norm_sq_eq_of_L2,DoubleIntegral.sq,DoubleIntegral.sq]
  calc
    _ = ∫ z : S × X, (ν.real univ)⁻¹ * ‖atPoint q z.1‖^2 ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [dup_ae ν q] with z hz
      rw [hz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,inv_pow,Real.sq_sqrt hm.le]
    _ = _ := by
      have hi := (memLp_two_iff_integrable_sq_norm (atPoint_mem q).aestronglyMeasurable).mp
        (atPoint_mem q)
      rw [integral_prod _ ((hi.comp_fst ν).const_mul _),← integral_add
        (DoubleIntegral.int_sq _) (DoubleIntegral.int_sq _)]
      apply integral_congr_ae
      filter_upwards with s
      rw [integral_const,smul_eq_mul,mul_inv_cancel_left₀ hm.ne',atPoint_sq]

def J (hm : 0 < ν.real univ) : Couple μ →ₗᵢ[ℝ] Lines μ ν where
  toFun := duplicate ν
  norm_map' := dup_norm hm
  map_add' p q := by
    apply Lp.ext
    filter_upwards [dup_ae ν (p+q),dup_ae ν p,dup_ae ν q,
      Lp.coeFn_add (duplicate ν p) (duplicate ν q),
      quasiMeasurePreserving_fst.ae (Lp.coeFn_add p.fst q.fst),
      quasiMeasurePreserving_fst.ae (Lp.coeFn_add p.snd q.snd)] with z hz hp hq hs hu hv
    rw [hz,hs,Pi.add_apply,hp,hq,← smul_add]
    unfold atPoint
    rw [WithLp.add_fst,WithLp.add_snd,hu,hv]
    rfl
  map_smul' c p := by
    apply Lp.ext
    filter_upwards [dup_ae ν (c • p),dup_ae ν p,Lp.coeFn_smul c (duplicate ν p),
      quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c p.fst),
      quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c p.snd)] with z hz hp hs hu hv
    rw [RingHom.id_apply,hz,hs,Pi.smul_apply,hp,smul_comm c]
    unfold atPoint
    rw [WithLp.smul_fst,WithLp.smul_snd,hu,hv]
    rfl

end TriOctagon.Driven.SpatialJoin
