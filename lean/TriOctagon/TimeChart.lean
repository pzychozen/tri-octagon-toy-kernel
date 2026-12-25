module

public import TriOctagon.DoubleIntegral

/-! Turn a Bochner L² slab into an actual future arrival history.
Zero extension is performed on the joint product, after uncoupling
the two measure coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Charts
open MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace DoubleIntegral Channel
open scoped RealInnerProductSpace

variable {X A : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A] {h : ℝ}


def band (h : ℝ) : Set (X × ℝ) := univ ×ˢ Ioc 0 h
theorem band_meas (h : ℝ) : MeasurableSet (band (X:=X) h) :=
  MeasurableSet.univ.prod measurableSet_Ioc

abbrev Block (μ : Measure X) (A : Type*) [NormedAddCommGroup A] (h : ℝ) :=
  Joint μ (volume.restrict (Ioc (0:ℝ) h)) A

theorem factor (μ : Measure X) [SFinite μ] (h : ℝ) :
    (μ.prod volume).restrict (band h) = μ.prod (volume.restrict (Ioc 0 h)) := by
  rw [band,← prod_restrict,restrict_univ]

omit [InnerProductSpace ℝ A] in
theorem ext_mem (u : Block μ A h) :
    MemLp ((band h).indicator u) 2 (μ.prod volume) := by
  rw [memLp_indicator_iff_restrict (band_meas _).nullMeasurableSet,factor]
  exact Lp.memLp u

def extend (u : Block μ A h) : Future μ A :=
  ⟨(ext_mem u).toLp _,by
    change quiet (fun _ => 0) ((ext_mem u).toLp _)
    filter_upwards [(ext_mem u).coeFn_toLp] with z hz ht
    rw [hz,indicator_of_notMem (show z ∉ band h from fun hm => not_lt.mpr ht hm.2.1)]⟩

theorem value (u : Block μ A h) :
    ∀ᵐ z ∂μ.prod volume, (extend u).val z = (band h).indicator u z :=
  (ext_mem u).coeFn_toLp

theorem band_integral (μ : Measure X) [SFinite μ] (h : ℝ) (f : X × ℝ → ℝ) :
    (∫ z, f z ∂μ.prod (volume.restrict (Ioc (0:ℝ) h))) =
    ∫ z, (band h).indicator f z ∂μ.prod volume := by
  rw [integral_indicator (band_meas h),factor]

theorem support (u : Block μ A h) : due (fun _ => h) (extend u).val := by
  filter_upwards [value u] with z hz ht
  rw [hz,indicator_of_notMem (show z ∉ band h from fun hm => not_lt.mpr hm.2.2 ht)]

theorem norm_extend (u : Block μ A h) : ‖extend u‖ = ‖u‖ := by
  change ‖(extend u).val‖ = ‖u‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [DoubleIntegral.sq,DoubleIntegral.sq,band_integral]
  apply integral_congr_ae
  filter_upwards [value u] with z hz
  rw [hz]
  by_cases hm : z ∈ band h <;> simp [hm]

theorem in_band {p : X × ℝ → Prop}
    (hp : ∀ᵐ z ∂μ.prod (volume.restrict (Ioc (0:ℝ) h)), p z) :
    ∀ᵐ z ∂μ.prod volume, z ∈ band h → p z := by
  rw [← factor] at hp
  exact (ae_restrict_iff' (band_meas h)).mp hp

def extendL : Block μ A h →ₗᵢ[ℝ] Future μ A where
  toFun := extend
  norm_map' := norm_extend
  map_add' u v := by
    apply Subtype.ext
    change (extend (u+v)).val = (extend u).val + (extend v).val
    apply Lp.ext
    filter_upwards [value u,value v,value (u+v),in_band (Lp.coeFn_add u v),
      Lp.coeFn_add (extend u).val (extend v).val] with z hu hv hw hq hz
    rw [hz,Pi.add_apply,hw,hu,hv]
    by_cases hm : z ∈ band h
    · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm,hq hm];rfl
    · simp [hm]
  map_smul' c u := by
    apply Subtype.ext
    change (extend (c • u)).val = c • (extend u).val
    apply Lp.ext
    filter_upwards [value u,value (c • u),in_band (Lp.coeFn_smul c u),
      Lp.coeFn_smul c (extend u).val] with z hu hw hq hz
    rw [hz,Pi.smul_apply,hw,hu]
    by_cases hm : z ∈ band h
    · rw [indicator_of_mem hm,indicator_of_mem hm,hq hm];rfl
    · simp [hm]

theorem exhaust (u : Future μ A) (hu : due (fun _ => h) u.val) :
    ∃ q : Block μ A h, extendL q = u := by
  have hm : MemLp u.val 2 (μ.prod (volume.restrict (Ioc (0:ℝ) h))) := by
    rw [← factor]
    exact (Lp.memLp u.val).mono_measure (Measure.restrict_le_self)
  refine ⟨hm.toLp _,Subtype.ext (Lp.ext ?_)⟩
  filter_upwards [in_band hm.coeFn_toLp,value (hm.toLp _),
    (show quiet (fun _ => 0) u.val from u.property),hu] with z hz he h0 ht
  change (extend (hm.toLp _)).val z = _
  rw [he]
  by_cases h₁ : z ∈ band h
  · rw [indicator_of_mem h₁,hz h₁]
  · rw [indicator_of_notMem h₁]
    rcases le_or_gt z.2 0 with ha|ha
    · exact (h0 ha).symm
    · exact (ht (lt_of_not_ge (fun h₂ => h₁ ⟨mem_univ _,ha,h₂⟩))).symm

variable [IsSeparable μ] [SeparableSpace A] [CompleteSpace A]

def first (μ : Measure X) [SFinite μ] [IsSeparable μ] (A : Type*) [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] [SeparableSpace A] (h : ℝ) :
    First μ A (Trace h (Lp A 2 μ)) h where
  put := extendL.comp interchange.symm.toLinearIsometry
  onto u := by
    refine ⟨fun hu => ?_,?_⟩
    · obtain ⟨v,hv⟩ := exhaust u hu
      refine ⟨interchange v,?_⟩
      change extendL (interchange.symm (interchange v)) = u
      rw [LinearIsometryEquiv.symm_apply_apply,hv]
    · rintro ⟨v,rfl⟩
      exact support (interchange.symm v)

def truncate (u : Block μ A h) (t : ℝ) : Block μ A h :=
  ((Lp.memLp u).indicator (band_meas t).nullMeasurableSet).toLp _

omit [CompleteSpace A] [SeparableSpace A] [IsSeparable μ] [InnerProductSpace ℝ A] [SFinite μ] in
theorem truncated (u : Block μ A h) (t : ℝ) :
    ∀ᵐ z ∂μ.prod (volume.restrict (Ioc (0:ℝ) h)), truncate u t z = (band t).indicator u z :=
  ((Lp.memLp u).indicator (band_meas t).nullMeasurableSet).coeFn_toLp

theorem cut_commutes (u : Block μ A h) (t : ℝ) :
    interchange (truncate u t) = cut (interchange u) t := by
  change asNest (truncate u t) = cut (asNest u) t
  apply Lp.ext
  filter_upwards [asNest_ae (truncate u t), asNest_ae u,sections (truncated u t),
    cut_ae (asNest u) t] with s hs hu hz he
  rw [he]
  by_cases hm : s ∈ Ioc (0:ℝ) t
  · rw [indicator_of_mem hm]
    apply Lp.ext
    filter_upwards [hs,hu,hz] with x hx hy hz'
    rw [hx,hy,hz',indicator_of_mem (show (x,s) ∈ band t from ⟨mem_univ _,hm⟩)]
  · rw [indicator_of_notMem hm]
    apply Lp.ext
    filter_upwards [hs,hz,Lp.coeFn_zero A 2 μ] with x hx hz' hy
    rw [hx,hz',indicator_of_notMem (show (x,s) ∉ band t from fun h' => hm h'.2),hy];rfl

theorem local_chart : LocalChart (first μ A h) := by
  intro a t _
  let u : Block μ A h := interchange.symm a
  have hu : interchange u = a := LinearIsometryEquiv.apply_symm_apply _ _
  have he : interchange.symm (cut a t) = truncate u t := by
    rw [← hu,← cut_commutes,LinearIsometryEquiv.symm_apply_apply]
  change ∀ᵐ z ∂μ.prod volume, (extend (interchange.symm (cut a t))).val z =
    if z.2 ≤ t then (extend u).val z else 0
  rw [he]
  filter_upwards [value (truncate u t),value u,in_band (truncated u t)] with z hz hu' ht
  rw [hz,hu']
  by_cases hm : z ∈ band h
  · rw [indicator_of_mem hm,indicator_of_mem hm,ht hm]
    by_cases h' : z.2 ≤ t
    · rw [indicator_of_mem (show z ∈ band t from ⟨mem_univ _,hm.2.1,h'⟩),ite_eq_left h']
    · rw [indicator_of_notMem (show z ∉ band t from fun h'' => h' h''.2.2),ite_eq_right h']
  · simp [hm]

end TriOctagon.Driven.Charts
