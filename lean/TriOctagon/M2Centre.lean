module

public import TriOctagon.M2Arc

/-! The normalized M2 centre has a removable residual at onset.
Only the host equations are used. No continuity or patch assumption
enters the calculation of the limit. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open M2Series (E2 O3)

variable {u : U}

def dividedArc (u : U) (a : ℝ) : V := fun i =>
  (BranchChart.q (model u (arcMu u a)) (arc u a) i - reflect (arc u a) i) /
    (if i.val < 3 then a^2 else a^3)

theorem arc_radial_limit (hu : Host u) (fx : FlipJet.Mu u u = u) (i : Site) :
    Tendsto (fun a => ((testOutput u a i).re - u i - a^2*unscale (m2 u) (StripGraph.coord i))/a^2)
      (𝓝[>] 0) (𝓝 0) := by
  have H := (arc_real hu fx i).divide.sub_const (unscale (m2 u) (StripGraph.coord i))
  rw [sub_self] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  field_simp

theorem arc_angular_limit (hu : Host u) (fx : FlipJet.Mu u u = u) (b : Bool) :
    Tendsto (fun a => (BranchChart.dot (BranchChart.basis u b)
      (fun i => (testOutput u a i).im) -
      -(a*(M2Series.main u b + a^2*arcY u*M2Series.other u b)))/a^3)
      (𝓝[>] 0) (𝓝 0) := by
  have H := (arc_imag hu fx b).divide.add_const (arcY u * M2Series.other u b)
  rw [neg_add_cancel] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  field_simp
  ring

theorem arc_limit (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Tendsto (dividedArc u) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [dividedArc,arc_quotient,Pi.zero_apply]
  fin_cases i
  · exact arc_radial_limit hu fx 0
  · have H := arc_radial_limit hu fx 1
    rw [show StripGraph.coord 1 = 1 by decide] at H
    exact H
  · have H := arc_radial_limit hu fx 2
    rw [show StripGraph.coord 2 = 2 by decide] at H
    exact H
  · have H := arc_angular_limit hu fx false
    simp only [M2Series.main,M2Series.other,Bool.false_eq_true,↓reduceIte,mul_neg,← sub_eq_add_neg] at H
    exact H
  · exact arc_angular_limit hu fx true

theorem amplitude_tendsto (hu : Host u) :
    Tendsto (fun μ => √(t μ (m2 u))) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have hs : Tendsto (fun μ => t μ (m2 u)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_div,t] using
      (show Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const (ν (m2 u))
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa using hs.sqrt,?_⟩
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  exact Real.sqrt_pos.mpr (div_pos (show 0 < μ from hμ) (centre_nu hu))

theorem arc_convert (hu : Host u) {μ : ℝ} (hp : 0 < μ) :
    dividedArc u (√(t μ (m2 u))) = residual u μ (m2 u) := by
  have ht : 0 < t μ (m2 u) := div_pos hp (centre_nu hu)
  have he := Real.sq_sqrt ht.le
  have ha : arcMu u (√(t μ (m2 u))) = μ := by
    rw [arcMu,he,t,div_mul_cancel₀ _ (centre_nu hu).ne']
  have hc : arc u (√(t μ (m2 u))) = chart u μ (m2 u) := by
    rw [arc,he]
    rfl
  funext i
  simp only [dividedArc,ha,hc,he,residual,ite_eq_right hp.ne',ordinary]

theorem centre_limit (hu : Host u) (fx : FlipJet.Mu u u = u) :
    Tendsto (fun μ => residual u μ (m2 u)) (𝓝[>] 0) (𝓝 0) := by
  apply ((arc_limit hu fx).comp (amplitude_tendsto hu)).congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ using arc_convert hu hμ

end TriOctagon.ABC
