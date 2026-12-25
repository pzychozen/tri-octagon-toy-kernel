module

public import TriOctagon.SpatialIntegral
public import Mathlib.MeasureTheory.Group.Integral

/-! Finite observation window on L²(ℝ) slices. Values outside the observed
time interval are zero. History may be extended by zero beyond its domain. -/

@[expose] public section
noncomputable section
namespace TriOctagon.History
open MeasureTheory Filter
open scoped RealInnerProductSpace

abbrev Time (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure ℝ)

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def mask (I : Set ℝ) (hI : MeasurableSet I) : Time E →ₗ[ℝ] Time E where
  toFun q := ((Lp.memLp q).indicator hI.nullMeasurableSet).toLp _
  map_add' p q := by
    have h (r : Time E) := ((Lp.memLp r).indicator hI.nullMeasurableSet).coeFn_toLp
    apply Lp.ext
    filter_upwards [h (p+q),Lp.coeFn_add
      (((Lp.memLp p).indicator hI.nullMeasurableSet).toLp _)
      (((Lp.memLp q).indicator hI.nullMeasurableSet).toLp _),h p,h q,Lp.coeFn_add p q]
      with t ht he hp hq ha
    rw [ht,he,Pi.add_apply,hp,hq]
    by_cases h' : t ∈ I
    · rw [Set.indicator_of_mem h',Set.indicator_of_mem h',Set.indicator_of_mem h',ha]
      rfl
    · simp [h']
  map_smul' a q := by
    have h (r : Time E) := ((Lp.memLp r).indicator hI.nullMeasurableSet).coeFn_toLp
    apply Lp.ext
    filter_upwards [h (a • q),Lp.coeFn_smul a
      (((Lp.memLp q).indicator hI.nullMeasurableSet).toLp _),h q,Lp.coeFn_smul a q]
      with t ht he hq ha
    simp only [RingHom.id_apply,ht,he,Pi.smul_apply,hq]
    by_cases h' : t ∈ I <;> simp [h',ha]

theorem restrict_norm {I : Set ℝ} (hI : MeasurableSet I) (q : Time E) :
    ‖mask I hI q‖ ≤ ‖q‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [((Lp.memLp q).indicator hI.nullMeasurableSet).coeFn_toLp] with t ht
  change ‖((Lp.memLp q).indicator hI.nullMeasurableSet).toLp _ t‖ ≤ _
  rw [ht]
  by_cases h : t ∈ I <;> simp [h]

def project {I : Set ℝ} (hI : MeasurableSet I) : Time E →L[ℝ] Time E :=
  (mask I hI).mkContinuous 1 (fun q => by simpa using restrict_norm hI q)

theorem projected {I : Set ℝ} (hI : MeasurableSet I) (q : Time E) :
    ∀ᵐ t : ℝ, project hI q t = I.indicator q t :=
  ((Lp.memLp q).indicator hI.nullMeasurableSet).coeFn_toLp

def lag (v : ℝ) : Time E →ₗᵢ[ℝ] Time E :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_sub_right volume v)

def window (T : ℝ) : Time E →L[ℝ] Time E :=
  project (measurableSet_Icc (a := 0) (b := T))

/-- The kernel entry is a map of whole time histories. -/
def entry (A : E →L[ℝ] F) (T θ b : ℝ) : Time E →L[ℝ] Time F :=
  b • ((window T).comp ((A.compLpL 2 volume).comp (lag θ).toContinuousLinearMap))

theorem entry_norm (A : E →L[ℝ] F) (T θ b : ℝ) (q : Time E) :
    ‖entry A T θ b q‖ ≤ |b| * (‖A‖ * ‖q‖) := by
  simp only [entry,smul_apply,ContinuousLinearMap.comp_apply,norm_smul,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (restrict_norm measurableSet_Icc (A.compLp (lag θ q))).trans
    ((A.norm_compLp_le _).trans_eq (by rw [LinearIsometry.norm_map]))

theorem entry_value (A : E →L[ℝ] F) (T θ b : ℝ) (q : Time E) :
    ∀ᵐ t : ℝ, entry A T θ b q t =
      (if t ∈ Set.Icc 0 T then b • A (q (t-θ)) else 0) := by
  let r := A.compLpL 2 volume (lag θ q)
  have hs : ∀ᵐ t : ℝ, lag θ q t = q (t-θ) :=
    Lp.coeFn_compMeasurePreserving q (measurePreserving_sub_right volume θ)
  have ha : ∀ᵐ t : ℝ, r t = A (lag θ q t) := A.coeFn_compLpL _
  have hw : ∀ᵐ t : ℝ, window T r t = (Set.Icc 0 T).indicator r t :=
    projected measurableSet_Icc r
  filter_upwards [Lp.coeFn_smul b (window T r),hw,ha,hs] with t ht hu he hv
  change (b • window T r : Time F) t = _
  rw [ht,Pi.smul_apply,hu]
  by_cases h : t ∈ Set.Icc 0 T <;> simp [h,he,hv]

variable [CompleteSpace E] [CompleteSpace F]

theorem future_value (A : E →L[ℝ] F) (T θ b : ℝ) (z : Time F) :
    ∀ᵐ u : ℝ, ContinuousLinearMap.adjoint (entry A T θ b) z u =
      (if u+θ ∈ Set.Icc 0 T then b • ContinuousLinearMap.adjoint A (z (u+θ)) else 0) := by
  let B := ContinuousLinearMap.adjoint A
  let J := B.compLpL 2 volume (window T z)
  let w : Time E := b • lag (-θ) J
  have hw : ∀ᵐ u : ℝ, w u =
      (if u+θ ∈ Set.Icc 0 T then b • B (z (u+θ)) else 0) := by
    have h : ∀ᵐ t : ℝ, lag (-θ) J t = J (t- -θ) :=
      Lp.coeFn_compMeasurePreserving J (measurePreserving_sub_right volume (-θ))
    have hi : ∀ᵐ t : ℝ, J t = B (window T z t) := B.coeFn_compLpL _
    have hz : ∀ᵐ t : ℝ, window T z t = (Set.Icc 0 T).indicator z t :=
      projected measurableSet_Icc z
    have he := (measurePreserving_add_right (volume : Measure ℝ) θ).quasiMeasurePreserving.ae
      (hi.and hz)
    filter_upwards [Lp.coeFn_smul b (lag (-θ) J),h,he] with u hu hv he'
    simp only [w,hu,Pi.smul_apply,hv,sub_neg_eq_add,he'.1,he'.2]
    by_cases h' : u+θ ∈ Set.Icc 0 T <;> simp [h']
  suffices eg : ContinuousLinearMap.adjoint (entry A T θ b) z = w by rw [eg]; exact hw
  apply ext_inner_right ℝ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_left,L2.inner_def,L2.inner_def,
    ← integral_add_right_eq_self (fun t => ⟪z t,entry A T θ b q t⟫) θ]
  apply integral_congr_ae
  have he := (measurePreserving_add_right (volume : Measure ℝ) θ).quasiMeasurePreserving.ae
    (entry_value A T θ b q)
  filter_upwards [he,hw] with u hu hv
  rw [hu,hv,add_sub_cancel_right]
  by_cases h : u+θ ∈ Set.Icc 0 T
  · simp only [h,ite_true,real_inner_smul_right,real_inner_smul_left,B,
      ContinuousLinearMap.adjoint_inner_left]
  · simp [h]

end TriOctagon.History
