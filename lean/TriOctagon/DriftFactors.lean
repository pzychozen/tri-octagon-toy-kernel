module

public import TriOctagon.ResponseDrift
public import Mathlib.Analysis.Analytic.Basic

/-! RD §§5–6. The inherited analytic D1 quotient is explicit input.
Local uniform positivity follows from compactness, including both endpoints. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Filter Topology

def plane : Submodule ℝ Vec where
  carrier := {x | centered x}
  zero_mem' := by simp [centered]
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    simp [centered,Finset.sum_add_distrib,hx,hy]
  smul_mem' := by
    intro t x hx
    change ∑ i, x i = 0 at hx
    simp [centered,← Finset.mul_sum,hx]

abbrev P := ↥plane
def response (r : P → Vec) (v : P × ℝ) := SC v.2 (r v.1)
def ratio (r : P → Vec) (s : P × ℝ → ℝ) (v : P × ℝ) := s v / response r v

theorem aligned_origin : aligned 0 1 := by
  intro i
  simp [sigma]

theorem response_analytic {r : P → Vec} (hr : AnalyticAt ℝ r 0) (hr₀ : r 0 = 1) (h : ℝ) :
    AnalyticAt ℝ (response r) (0,h) := by
  have hd : AnalyticAt ℝ (fun v : P × ℝ => r v.1) (0,h) :=
    hr.comp (f := Prod.fst) ((ContinuousLinearMap.fst ℝ P ℝ).analyticAt _)
  have hd' : AnalyticAt ℝ (fun v : P × ℝ => v.2) (0,h) :=
    (ContinuousLinearMap.snd ℝ P ℝ).analyticAt _
  have hv (i : Site) : AnalyticAt ℝ (fun v : P × ℝ => r v.1 i) (0,h) :=
    ((ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).analyticAt _).comp hd
  have hs : AnalyticAt ℝ (fun v : P × ℝ => sigma (r v.1)) (0,h) := by
    simp only [sigma,NormalForms.sum3]
    exact ((hv 0).add (hv 1)).add (hv 2)
  have hp (i j : Site) : AnalyticAt ℝ (fun v : P × ℝ => pair (r v.1) i j) (0,h) := by
    unfold pair
    exact ((hv i).add (hv j)).add (hs.div ((analyticAt_const.mul (hv i)).mul (hv j))
      (by simp [hr₀]))
  have hq : AnalyticAt ℝ (fun v : P × ℝ => Q (r v.1)) (0,h) :=
    ((hp 0 1).mul (hp 0 2)).mul (hp 1 2)
  have hs₃ : AnalyticAt ℝ (fun v : P × ℝ => s₃ (r v.1)) (0,h) :=
    ((hv 0).mul (hv 1)).mul (hv 2)
  have hk : AnalyticAt ℝ (fun v : P × ℝ => Kh v.2 (r v.1)) (0,h) := by
    have hc (a : ℝ) : AnalyticAt ℝ (fun _ : P × ℝ => a) (0,h) := analyticAt_const
    have hdv (a : ℝ) (ha : a ≠ 0) := hd'.div (hc a) ha
    have hq' := ((hd'.pow 2).mul (hs.pow 3)).div (hc 360) (by norm_num)
    have hmid := (hdv 90 (by norm_num)).sub ((hd'.pow 2).div (hc 180) (by norm_num))
    have hpair := (((hv 0).mul (hv 1)).add ((hv 0).mul (hv 2))).add ((hv 1).mul (hv 2))
    exact (hq'.add ((hmid.mul hs).mul hpair)).add
      (((hdv 20 (by norm_num)).sub (hc (1/15))).mul hs₃)
  have hsc : AnalyticAt ℝ (fun v : P × ℝ => scale v.2 (r v.1)) (0,h) := by
    unfold scale
    exact ((show AnalyticAt ℝ (fun v : P × ℝ => 1-3*v.2/10) (0,h) by
      fun_prop (disch := norm_num)).mul hk).div (analyticAt_const.mul (hs₃.pow 2))
        (by simp [hr₀,s₃])
  exact hsc.neg.div hq (by rw [hr₀]; exact (Q_pos aligned_origin).ne')

/-- The paired sign test on the full centered coefficient plane. The
unnormalized observables vanish trivially at h=0. -/
theorem uniform_factors {r : P → Vec} {s : P × ℝ → ℝ}
    (hr : AnalyticAt ℝ r 0) (hr₀ : r 0 = 1)
    (hs : ∀ h ∈ rangeH, AnalyticAt ℝ s (0,h) ∧ s (0,h) = cD h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : P, ‖x‖ < δ → ∀ h ∈ rangeH,
      0 < response r (x,h) ∧ 0 < s (x,h) ∧ 0 < ratio r s (x,h) ∧
      AnalyticAt ℝ (response r) (x,h) ∧ AnalyticAt ℝ s (x,h) ∧
      AnalyticAt ℝ (ratio r s) (x,h) := by
  have hu : ∀ᶠ x : P in 𝓝 0, ∀ h ∈ rangeH,
      0 < response r (x,h) ∧ 0 < s (x,h) ∧ 0 < ratio r s (x,h) ∧
      AnalyticAt ℝ (response r) (x,h) ∧ AnalyticAt ℝ s (x,h) ∧
      AnalyticAt ℝ (ratio r s) (x,h) := by
    apply (show IsCompact rangeH from isCompact_Icc).eventually_forall_of_forall_eventually
    intro h hh
    obtain ⟨hd,he⟩ := hs h hh
    have hc := response_analytic hr hr₀ h
    have hp : 0 < response r (0,h) := by
      change 0 < SC h (r 0)
      rw [hr₀,leading_response]
      exact lt_of_lt_of_le (by norm_num) (lower_response hh)
    have ht : 0 < s (0,h) := he.symm ▸ lt_of_lt_of_le (by positivity) (lower_drift hh)
    filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hp,
      continuousAt_const.eventually_lt hd.continuousAt ht,
      hc.eventually_analyticAt,hd.eventually_analyticAt] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,div_pos h₂ h₁,h₃,h₄,h₄.div h₃ h₁.ne'⟩
  obtain ⟨δ,hδ,hv⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨δ,hδ,fun x hx => hv (by simpa [Metric.mem_ball] using hx)⟩

theorem correspondence {x r : Vec} {h s : ℝ} (ha : aligned x r)
    (hc : 0 < SC h r) (hs : 0 < s) :
    (normalized h r = 0 ↔ x 0 = x 1 ∨ x 1 = x 2 ∨ x 2 = x 0) ∧
    (A x * s = 0 ↔ normalized h r = 0) ∧
    (0 < normalized h r ↔ 0 < A x * s) ∧
    (normalized h r < 0 ↔ A x * s < 0) ∧
    A x*s = s/SC h r * normalized h r := by
  rw [response_factor ha]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mul_eq_zero,or_iff_left hc.ne',zero_lines]
  · simp [hs.ne',hc.ne']
  · rw [mul_pos_iff_of_pos_right hc,mul_pos_iff_of_pos_right hs]
  · constructor
    · intro he
      exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left he hc.le) hs
    · intro he
      exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left he hs.le) hc
  · field_simp

end TriOctagon.ResponseDrift
