module

public import TriOctagon.TimeSlices
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Analysis.Convex.StrictConvexSpace

/-! GM01 INH-04 and WT §9. Compare a prescribed endpoint delay with
travel along an added rectifiable path. A single WT entry on a known
pulse can resolve a strict detour inside the observation window. -/
@[expose] public section
noncomputable section
namespace TriOctagon.RouteDelay
open Set Filter MeasureTheory History

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [StrictConvexSpace ℝ P]

def length (γ : ℝ → P) := (eVariationOn γ (Icc 0 1)).toReal
def chord (γ : ℝ → P) := dist (γ 0) (γ 1)

variable {γ : ℝ → P} {c T θ τ : ℝ}

omit [NormedSpace ℝ P] [StrictConvexSpace ℝ P] in
theorem via_point (h : BoundedVariationOn γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (γ 0) (γ t) + dist (γ t) (γ 1) ≤ length γ := by
  have hs := eVariationOn.Icc_add_Icc γ ht.1 ht.2 (mem_univ t)
  simp only [univ_inter] at hs
  have hb := add_le_add
    (eVariationOn.edist_le γ (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1))
    (eVariationOn.edist_le γ (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2))
  rw [hs,edist_dist,edist_dist,← ENNReal.ofReal_add dist_nonneg dist_nonneg] at hb
  simpa [length, ENNReal.toReal_ofReal (add_nonneg dist_nonneg dist_nonneg)] using
    ENNReal.toReal_mono h hb

omit [NormedSpace ℝ P] [StrictConvexSpace ℝ P] in
theorem endpoint_bound (h : BoundedVariationOn γ (Icc 0 1)) : chord γ ≤ length γ := by
  simpa [chord] using via_point h (left_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))

theorem straight (h : BoundedVariationOn γ (Icc 0 1)) (he : length γ = chord γ)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ segment ℝ (γ 0) (γ 1) := by
  have heq := le_antisymm ((via_point h ht).trans he.le) (dist_triangle _ _ _)
  rw [mem_segment_iff_sameRay,sameRay_iff_norm_add]
  rw [show γ t - γ 0 + (γ 1 - γ t) = γ 1 - γ 0 by abel]
  simpa only [chord,dist_eq_norm'] using heq.symm

theorem detour (h : BoundedVariationOn γ (Icc 0 1)) (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hg : γ t ∉ segment ℝ (γ 0) (γ 1)) :
    chord γ / c < length γ / c :=
  div_lt_div_of_pos_right ((endpoint_bound h).lt_of_ne fun e => hg (straight h e.symm ht)) hc

omit [NormedSpace ℝ P] [StrictConvexSpace ℝ P] in
theorem same_age (hd : 0 < chord γ) (hc : 0 < c)
    {v : ℝ} (hv : 0 < v) :
    length γ / v = chord γ / c ↔ v = c*length γ/chord γ := by
  rw [div_eq_div_iff hv.ne' hc.ne',eq_div_iff hd.ne']
  constructor <;> intro he <;> linarith

theorem retiming (h : BoundedVariationOn γ (Icc 0 1)) (hd : 0 < chord γ) (hc : 0 < c)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hg : γ t ∉ segment ℝ (γ 0) (γ 1)) :
    ∃! v : ℝ, c < v ∧ length γ/v = chord γ/c := by
  have hh : chord γ < length γ :=
    (endpoint_bound h).lt_of_ne fun e => hg (straight h e.symm ht)
  have hl : c < c*length γ/chord γ := (lt_div_iff₀ hd).mpr (mul_lt_mul_of_pos_left hh hc)
  refine ⟨_,⟨hl,(same_age hd hc (hc.trans hl)).mpr rfl⟩,?_⟩
  exact fun v hv => (same_age hd hc (hc.trans hv.1)).mp hv.2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def pulse (e : E) : Time E :=
  indicatorConstLp 2 (measurableSet_Icc (a:=(0:ℝ)) (b:=1)) measure_Icc_lt_top.ne e

omit [InnerProductSpace ℝ E] in
theorem pulse_at (e : E) (θ : ℝ) : ∀ᵐ t : ℝ, pulse e (t-θ) =
    (Icc 0 1).indicator (fun _ => e) (t-θ) := by
  exact (measurePreserving_sub_right (volume : Measure ℝ) θ).quasiMeasurePreserving.ae
    (indicatorConstLp_coeFn (p:=2) (hs:=measurableSet_Icc) (hμs:=measure_Icc_lt_top.ne) (c:=e))

/-- Distinction on a positive-duration interval. The incoming waveform
is known here and the later gain may even be changed. -/
theorem distinguish (hθ : 0 ≤ θ) (hT : θ < T) (hτ : θ < τ)
    (A : E →L[ℝ] F) (e : E) (he : A e ≠ 0) {b : ℝ} (hb : b ≠ 0) (d : ℝ) :
    entry A T θ b (pulse e) ≠ entry A T τ d (pulse e) := by
  intro eq
  let r := min (min T τ) (θ+1)
  have hr : θ < r := lt_min (lt_min hT hτ) (by linarith)
  have hz : ∀ᵐ t : ℝ, t ∉ Ioo θ r := by
    filter_upwards [entry_value A T θ b (pulse e),entry_value A T τ d (pulse e),
      pulse_at e θ,pulse_at e τ] with t h₁ h₂ h₃ h₄
    intro ht
    obtain ⟨⟨htT,htτ⟩,htu⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp ht.2)
    have ht₀ := ht.1
    have hwin : t ∈ Icc (0:ℝ) T := ⟨hθ.trans ht₀.le,htT.le⟩
    have hin : t-θ ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have hout : t-τ ∉ Icc (0:ℝ) 1 := fun h => (sub_neg.mpr htτ).not_ge h.1
    rw [eq,h₂] at h₁
    simp only [hwin,↓reduceIte,h₃,h₄,indicator_of_mem hin,indicator_of_notMem hout,
      map_zero,smul_zero] at h₁
    exact (smul_ne_zero hb he) h₁.symm
  have hn : volume (Ioo θ r) = 0 := by
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hz
  rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hn
  linarith

theorem detour_detected (h : BoundedVariationOn γ (Icc 0 1)) (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hg : γ t ∉ segment ℝ (γ 0) (γ 1))
    (hT : chord γ / c < T) (A : E →L[ℝ] F) (e : E) (he : A e ≠ 0)
    {b : ℝ} (hb : b ≠ 0) (d : ℝ) :
    entry A T (chord γ/c) b (pulse e) ≠ entry A T (length γ/c) d (pulse e) :=
  distinguish (div_nonneg dist_nonneg hc.le) hT (detour h hc ht hg) A e he hb d

omit [NormedSpace ℝ P] [StrictConvexSpace ℝ P] in
/-- At fixed nonzero gain the pulse resolves the delay. Without an
independent speed it identifies only a length-to-speed ratio. -/
theorem pulse_iff (hγ : BoundedVariationOn γ (Icc 0 1)) (hd : 0 < chord γ) (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (hT : chord γ/c < T) (A : E →L[ℝ] F) (e : E) (he : A e ≠ 0) {b : ℝ} (hb : b ≠ 0) :
    entry A T (chord γ/c) b (pulse e) = entry A T (length γ/v) b (pulse e) ↔
    v = c*length γ/chord γ := by
  rw [← same_age hd hc hv]
  constructor
  · intro eq
    rcases lt_trichotomy (length γ/v) (chord γ/c) with h|h|h
    · have hn : 0 ≤ length γ := hd.le.trans (endpoint_bound hγ)
      exact False.elim (distinguish (div_nonneg hn hv.le) (h.trans hT) h A e he hb b eq.symm)
    · exact h
    · exact False.elim (distinguish (div_nonneg hd.le hc.le) hT h A e he hb b eq)
  · intro eq; rw [eq]

end TriOctagon.RouteDelay
