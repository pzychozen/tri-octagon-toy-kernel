module

public import TriOctagon.ChannelMotion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Real L² over a product measure and iterated Bochner L². -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.DoubleIntegral
open MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace
open scoped RealInnerProductSpace

variable {X T A : Type*} [MeasurableSpace X] [MeasurableSpace T]
  {μ : Measure X} {ν : Measure T} [SFinite μ] [SFinite ν]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]


omit [SFinite ν] in
theorem by_distance {G : Type*} [MetricSpace G] [SecondCountableTopology G] {f : T → G}
    (ha : ∀ y : G, AEMeasurable (fun t => dist (f t) y) ν) :
    AEStronglyMeasurable f ν := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  suffices hn : NullMeasurable f ν from hn.aemeasurable.aestronglyMeasurable
  change @Measurable (NullMeasurableSpace T ν) G _ _ f
  apply measurable_of_isOpen
  intro s hs
  choose r hr hr' using fun x : s => Metric.isOpen_iff.mp hs x.val x.property
  let U (x : s) := Metric.ball x.val (r x)
  have hu : s = ⋃ i, U i := by
    apply Set.Subset.antisymm
    · exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩
    · exact iUnion_subset hr'
  obtain ⟨I,hI,he⟩ := isOpen_iUnion_countable U (fun _ => Metric.isOpen_ball)
  change NullMeasurableSet (f ⁻¹' s) ν
  rw [hu,← he,preimage_iUnion₂]
  apply NullMeasurableSet.biUnion hI
  intro i _
  exact nullMeasurableSet_lt (ha i.val) (aemeasurable_const (b:=r i))

abbrev Joint (μ : Measure X) (ν : Measure T) (A : Type*) [NormedAddCommGroup A] :=
  Lp A 2 (μ.prod ν)

abbrev Nest (μ : Measure X) (ν : Measure T) (A : Type*) [NormedAddCommGroup A] :=
  Lp (Lp A 2 μ) 2 ν

theorem sections {p : X × T → Prop} (hp : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, p (x,t) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hp)

open scoped Classical in
def slice (u : Joint μ ν A) (t : T) :=
  if hf : MemLp (fun x => u (x,t)) 2 μ then hf.toLp _ else 0

omit [SFinite μ] [SFinite ν] [InnerProductSpace ℝ A] in
theorem int_sq (u : Lp A 2 μ) : Integrable (fun x => ‖u x‖^2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)

omit [InnerProductSpace ℝ A] in
theorem at_slice (u : Joint μ ν A) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, slice u t x = u (x,t) := by
  filter_upwards [(Lp.memLp u).aestronglyMeasurable.prodMk_right,(int_sq u).prod_left_ae]
    with t hm hi
  have he : MemLp (fun x => u (x,t)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm).mpr hi
  rw [slice,dite_eq_left he]
  exact he.coeFn_toLp

omit [SFinite μ] in
theorem sq (u : Lp A 2 μ) : ‖u‖^2 = ∫ x, ‖u x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem slice_sq (u : Joint μ ν A) :
    ∀ᵐ t ∂ν, ‖slice u t‖^2 = ∫ x, ‖u (x,t)‖^2 ∂μ := by
  filter_upwards [at_slice u] with t ht
  rw [sq]
  exact integral_congr_ae (ht.mono fun x hx => by dsimp only; rw [hx])

variable [IsSeparable μ] [SeparableSpace A]

theorem slice_mem (u : Joint μ ν A) : MemLp (slice u) 2 ν := by
  have hm : AEStronglyMeasurable (slice u) ν := by
    have : Fact ((2:ENNReal) ≠ ⊤) := ⟨by simp⟩
    apply by_distance
    intro y
    have hz : AEStronglyMeasurable (fun z : X × T => ‖u z - y z.1‖^2) (μ.prod ν) :=
      ((Lp.memLp u).aestronglyMeasurable.sub (Lp.memLp y).aestronglyMeasurable.comp_fst).norm.pow _
    refine hz.prod_swap.integral_prod_right'.aemeasurable.sqrt.congr ?_
    filter_upwards [at_slice u] with t ht
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (slice u t - y)),sq]
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards [ht,Lp.coeFn_sub (slice u t) y] with x hx hy
    rw [hy,Pi.sub_apply,hx]
    rfl
  exact (memLp_two_iff_integrable_sq_norm hm).mpr
    ((int_sq u).integral_prod_right.congr ((slice_sq u).mono fun _ h => h.symm))

def asNest (u : Joint μ ν A) : Nest μ ν A := (slice_mem u).toLp _

theorem asNest_ae (u : Joint μ ν A) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, asNest u t x = u (x,t) := by
  filter_upwards [(slice_mem u).coeFn_toLp,at_slice u] with t ht hs
  change asNest u t = slice u t at ht
  rw [ht]
  exact hs

theorem asNest_norm (u : Joint μ ν A) : ‖asNest u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq,sq,integral_prod_symm _ (int_sq u)]
  apply integral_congr_ae
  filter_upwards [(slice_mem u).coeFn_toLp,slice_sq u] with t ht hs
  change asNest u t = slice u t at ht
  rw [ht,hs]

/-- Take the inner L² class on each slice, replacing exceptional slices by zero. -/
def curryL : Joint μ ν A →ₗᵢ[ℝ] Nest μ ν A where
  toFun := asNest
  norm_map' := asNest_norm
  map_add' u v := by
    apply Lp.ext
    filter_upwards [asNest_ae (u+v),asNest_ae u,asNest_ae v,sections (Lp.coeFn_add u v),
      Lp.coeFn_add (asNest u) (asNest v)] with t ht hu hv ha hsum
    rw [hsum,Pi.add_apply]
    apply Lp.ext
    filter_upwards [ht,hu,hv,ha,Lp.coeFn_add (asNest u t) (asNest v t)]
      with x hx hx' hx'' he he'
    rw [hx,he,Pi.add_apply,he',Pi.add_apply,hx',hx'']
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [asNest_ae (c • u),asNest_ae u,sections (Lp.coeFn_smul c u),
      Lp.coeFn_smul c (asNest u)] with t ht hu ha hsum
    rw [RingHom.id_apply,hsum,Pi.smul_apply]
    apply Lp.ext
    filter_upwards [ht,hu,ha,Lp.coeFn_smul c (asNest u t)] with x hx hx' he he'
    rw [hx,he,Pi.smul_apply,he',Pi.smul_apply,hx']

variable [CompleteSpace A] [IsFiniteMeasure ν]

theorem surjective : Function.Surjective (curryL (μ:=μ) (ν:=ν) (A:=A)) := by
  let L : Joint μ ν A →ₗᵢ[ℝ] Nest μ ν A := curryL
  change ∀ y, y ∈ Set.range L
  refine Lp.induction (p:=2) (μ:=ν) (E:=Lp A 2 μ) (by simp) (fun y => y ∈ Set.range L) ?_ ?_ ?_
  · intro c S hs hS
    let R : Set (X × T) := Prod.snd ⁻¹' S
    have hr : MeasurableSet R := measurable_snd hs
    have hm := ((Lp.memLp c).comp_fst ν).indicator hr.nullMeasurableSet
    refine ⟨hm.toLp _,?_⟩
    rw [Lp.simpleFunc.coe_indicatorConst]
    apply Lp.ext
    filter_upwards [asNest_ae (hm.toLp _),sections hm.coeFn_toLp,
      indicatorConstLp_coeFn (p:=2) (hs:=hs) (hμs:=hS.ne) (c:=c)] with t ht hu hv
    rw [hv]
    change asNest _ t = _
    by_cases he : t ∈ S
    · rw [indicator_of_mem he]
      apply Lp.ext
      filter_upwards [ht,hu] with x hx ha
      rw [hx,ha,indicator_of_mem (show (x,t) ∈ R from he)]
    · rw [indicator_of_notMem he]
      apply Lp.ext
      filter_upwards [ht,hu,Lp.coeFn_zero A 2 μ] with x hx ha hz
      rw [hx,ha,indicator_of_notMem (show (x,t) ∉ R from he),hz];rfl
  · rintro f g hf hg _ ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,hu,hv]⟩
  · exact L.isometry.isClosedEmbedding.isClosed_range

def interchange : Joint μ ν A ≃ₗᵢ[ℝ] Nest μ ν A :=
  LinearIsometryEquiv.ofSurjective curryL surjective

end TriOctagon.Driven.DoubleIntegral
