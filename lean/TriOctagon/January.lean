module

public import TriOctagon.OperatorHistory
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-! SRG Origins §7.3, equation (25). The two January compressors use
the same plateau levels but have different symmetry and smoothness. -/
@[expose] public section
noncomputable section
namespace TriOctagon.January
open Filter Topology Set Real

def cap (L x : ℝ) := min (exp L) (max (exp (-L)) x)
def paper (L ε x : ℝ) :=
  if x = 0 then 1 else if 0 < x then cap L (x+ε) else cap L ((|x|+ε)⁻¹)
def signed (L ε x : ℝ) :=
  if x = 0 then 0 else if 0 < x then cap L (x+ε) else -cap L (|x|+ε)

theorem historical : paper 9 OperatorHistory.offset = OperatorHistory.paper ∧
    signed 9 OperatorHistory.offset = OperatorHistory.signed := ⟨rfl,rfl⟩

variable {L ε x : ℝ}

theorem levels (h : 0 < L) : exp (-L) < 1 ∧ 1 < exp L :=
  ⟨by simpa using exp_lt_exp.mpr (neg_neg_of_pos h),one_lt_exp_iff.mpr h⟩

theorem cap_inv (h : 0 < L) (hp : 0 < x) : cap L x⁻¹ = (cap L x)⁻¹ := by
  have ht := (levels h).1.trans (levels h).2
  by_cases hl : x ≤ exp (-L)
  · have he : exp L ≤ x⁻¹ := by simpa [exp_neg] using one_div_le_one_div_of_le hp hl
    rw [cap,cap,max_eq_left hl,min_eq_right ht.le,min_eq_left (le_max_of_le_right he)]
    simp [exp_neg]
  by_cases hh : exp L ≤ x
  · have he : x⁻¹ ≤ exp (-L) := by simpa [exp_neg] using one_div_le_one_div_of_le (exp_pos _) hh
    rw [cap,cap,max_eq_left he,min_eq_right ht.le,min_eq_left (le_max_of_le_right hh),exp_neg]
  have h₁ : x⁻¹ ≤ exp L := by simpa [exp_neg] using one_div_le_one_div_of_le (exp_pos _) (not_le.mp hl).le
  have h₂ : exp (-L) ≤ x⁻¹ := by simpa [exp_neg] using one_div_le_one_div_of_le hp (not_le.mp hh).le
  simp only [cap,max_eq_right h₂,min_eq_right h₁,max_eq_right (not_le.mp hl).le,
    min_eq_right (not_le.mp hh).le]

theorem cap_pos (L x : ℝ) : 0 < cap L x :=
  lt_min (exp_pos _) (lt_max_of_lt_left (exp_pos _))

theorem symmetry (h : 0 < L) (e : 0 < ε) (hx : 0 < x) :
    paper L ε x * paper L ε (-x) = 1 ∧ signed L ε (-x) = -signed L ε x := by
  simp [paper,signed,hx,hx.ne',not_lt.mpr (neg_nonpos.mpr hx.le),abs_of_pos hx,
    cap_inv h (add_pos hx e), (cap_pos L (x+ε)).ne']

theorem plateau (h : 0 < L) (e : 0 < ε) :
    ∃ x y, x ≠ y ∧ paper L ε x = paper L ε y ∧ signed L ε x = signed L ε y := by
  have hv := (levels h).2
  have hu := exp_pos L
  have he : exp L ≤ exp L + 1 + ε := by linarith
  refine ⟨exp L,exp L+1,by linarith,?_⟩
  have hh : 0 < exp L+1 := by positivity
  simp only [paper,signed,hu.ne',hu,hh.ne',hh,↓reduceIte,cap,
    min_eq_left (le_max_of_le_right he),
    min_eq_left (le_max_of_le_right (le_add_of_nonneg_right e.le)),and_self]

theorem signed_jump (L ε : ℝ) : ¬ContinuousAt (signed L ε) 0 := by
  have hr : Tendsto (signed L ε) (𝓝[>] 0) (𝓝 (cap L ε)) := by
    have hc : Continuous (fun z => cap L (z+ε)) := by unfold cap; fun_prop
    have h₁ : Tendsto (fun z => cap L (z+ε)) (𝓝[>] 0) (𝓝 (cap L ε)) :=
      by simpa only [ContinuousWithinAt,zero_add] using hc.continuousWithinAt (s:=Ioi 0) (x:=0)
    apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : 0 < z := hz
    simp [signed,hp.ne',hp]
  intro hs
  have he := tendsto_nhds_unique hr (hs.tendsto.mono_left nhdsWithin_le_nhds)
  simp [signed,(cap_pos L ε).ne'] at he

theorem zero_gain (C : ℝ → ℝ) (P : ℝ → ℝ) : (fun v => C (0 * P v)) = fun _ => C 0 :=
  by simp

theorem cap_unit (h : 0 < L) : cap L x = 1 ↔ x = 1 := by
  obtain ⟨hu,hv⟩ := levels h
  unfold cap
  constructor
  · intro he
    have ha := (min_le_iff.mp he.le).resolve_left hv.not_ge
    have hb := (le_max_iff.mp (le_min_iff.mp he.ge).2).resolve_left hu.not_ge
    exact le_antisymm (max_le_iff.mp ha).2 hb
  · rintro rfl
    rw [max_eq_right hu.le,min_eq_right hv.le]

theorem right (h : 0 < L) :
    ∀ᶠ z in 𝓝 (0:ℝ), 0 ≤ z → paper L 1 z = 1+z := by
  obtain ⟨hu,hv⟩ := levels h
  filter_upwards [Iio_mem_nhds (show 0 < exp L - 1 by linarith)] with z hz hp
  rcases hp.eq_or_lt with he|he
  · simp [paper,← he]
  have hb : z < exp L - 1 := hz
  simp [paper,he,he.ne',cap,max_eq_right (show exp (-L) ≤ z+1 by linarith),
    min_eq_right (show z+1 ≤ exp L by linarith),add_comm]

theorem left (h : 0 < L) :
    ∀ᶠ z in 𝓝 (0:ℝ), z ≤ 0 → paper L 1 z = (1-z)⁻¹ := by
  obtain ⟨hu,hv⟩ := levels h
  filter_upwards [Ioi_mem_nhds (show 1-exp L < 0 by linarith)] with z hz hp
  rcases hp.eq_or_lt with he|he
  · simp [paper,he]
  have hb : 1-exp L < z := hz
  rw [paper,ite_eq_right he.ne,ite_eq_right he.not_gt,abs_of_neg he,
    show -z+1 = 1-z by ring,cap_inv h (by linarith)]
  rw [cap,max_eq_right (by linarith),min_eq_right (by linarith)]

theorem Lderiv (hx : x < 1) :
    HasDerivAt (fun z : ℝ => (1-z)⁻¹) ((1-x)^2)⁻¹ x := by
  simpa only [neg_neg,one_div] using!
    (((hasDerivAt_id' x).const_sub 1).inv (by linarith : (1:ℝ)-x ≠ 0))

theorem derivative (h : 0 < L) : HasDerivAt (paper L 1) 1 0 := by
  have hl : HasDerivAt (fun z : ℝ => (1-z)⁻¹) 1 0 := by
    simpa using Lderiv (show (0:ℝ) < 1 by norm_num)
  have hr : HasDerivAt (fun z : ℝ => 1+z) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add 1
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
  apply HasDerivWithinAt.union (s:=Iic 0) (t:=Ici 0)
  · apply hl.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (mem_Iic.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin, (left h).filter_mono nhdsWithin_le_nhds]
      with z hz hq using hq hz
  · apply hr.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin, (right h).filter_mono nhdsWithin_le_nhds]
      with z hz hq using hq hz

theorem continuity (h : 0 < L) : ContinuousAt (paper L ε) 0 ↔ ε = 1 := by
  constructor
  · intro hc
    have hr : Tendsto (paper L ε) (𝓝[>] 0) (𝓝 (cap L ε)) := by
      have he : Continuous (fun z => cap L (z+ε)) := by unfold cap; fun_prop
      have h₁ : Tendsto (fun z => cap L (z+ε)) (𝓝[>] 0) (𝓝 (cap L ε)) :=
        by simpa only [ContinuousWithinAt,zero_add] using he.continuousWithinAt (s:=Ioi 0) (x:=0)
      apply h₁.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hp : 0 < z := hz
      simp [paper,hp.ne',hp]
    apply (cap_unit h).mp
    have he := tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)
    simpa [paper] using he
  · rintro rfl
    exact (derivative h).continuousAt

def slope (x : ℝ) := ((1 - min x 0)^2)⁻¹

theorem local_derivative (h : 0 < L) :
    ∀ᶠ z in 𝓝 (0:ℝ), HasDerivAt (paper L 1) (slope z) z := by
  filter_upwards [eventually_eventually_nhds.mpr (left h),
    eventually_eventually_nhds.mpr (right h)] with z hl hr
  rcases lt_trichotomy z 0 with hq|hq|hq
  · rw [slope,min_eq_left hq.le]
    refine (Lderiv (hq.trans (by norm_num))).congr_of_eventuallyEq ?_
    filter_upwards [hl,Iio_mem_nhds hq] with y ey hy using ey (le_of_lt hy)
  · subst z
    simpa [slope] using derivative h
  · have hp : HasDerivAt (fun z : ℝ => 1+z) (slope z) z := by
      simpa [slope,min_eq_right hq.le] using (hasDerivAt_id' z).const_add 1
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [hr,Ioi_mem_nhds hq] with y ey hy using ey (le_of_lt hy)

theorem slope_continuous (h : 0 < L) : ContinuousAt (deriv (paper L 1)) 0 := by
  have hc : ContinuousAt slope 0 := by
    unfold slope
    exact ((continuousAt_const.sub (continuousAt_id.min continuousAt_const)).pow 2).inv₀
      (by norm_num)
  have he : deriv (paper L 1) =ᶠ[𝓝 0] slope := (local_derivative h).mono (fun _ hv => hv.deriv)
  exact hc.congr he.symm

theorem second_sides (h : 0 < L) :
    HasDerivWithinAt (deriv (paper L 1)) 2 (Iic 0) 0 ∧
    HasDerivWithinAt (deriv (paper L 1)) 0 (Ici 0) 0 := by
  have e := (local_derivative h).mono (fun _ hv => hv.deriv)
  have hd : HasDerivAt (fun z : ℝ => ((1-z)^2)⁻¹) 2 0 := by
    have ht := (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).inv (by norm_num)
    simpa using! ht
  constructor
  · apply hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ (mem_Iic.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with z hz he
    rw [he,slope,min_eq_left hz]
  · apply (hasDerivAt_const (0:ℝ) (1:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem _
      (mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin,e.filter_mono nhdsWithin_le_nhds] with z hz he
    simp only [he,slope,min_eq_right hz,sub_zero,one_pow,inv_one]

theorem not_twice (h : 0 < L) : ¬DifferentiableAt ℝ (deriv (paper L 1)) 0 := by
  intro hd
  have a := (second_sides h).1.derivWithin (uniqueDiffWithinAt_Iic 0)
  have b := (second_sides h).2.derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hd.derivWithin (uniqueDiffWithinAt_Iic 0)] at a
  rw [hd.derivWithin (uniqueDiffWithinAt_Ici 0)] at b
  linarith

end TriOctagon.January
