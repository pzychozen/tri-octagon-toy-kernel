module

public import TriOctagon.ABCSmooth
public import TriOctagon.ABCImplicit

/-! Joint regularity of the normalized equation for positive μ. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip FlipArithmetic Filter Topology

variable {u : U} {f : ℝ → V} {μ : ℝ} {x : V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E} {s : E → ℝ} {v : E → V}

theorem t_smooth (hs : ContDiffAt ℝ ⊤ s p) (hv : ContDiffAt ℝ ⊤ v p)
    (hn : 0 < ν (v p)) : ContDiffAt ℝ ⊤ (fun b => t (s b) (v b)) p :=
  hs.div (((contDiffAt_pi.mp hv) 4).mul contDiffAt_const) hn.ne'

theorem chart_smooth (u : U) (hs : ContDiffAt ℝ ⊤ s p) (hv : ContDiffAt ℝ ⊤ v p)
    (hm : 0 < s p) (hn : 0 < ν (v p)) :
    ContDiffAt ℝ ⊤ (fun b => chart u (s b) (v b)) p := by
  have hc (i : I) : ContDiffAt ℝ ⊤ (fun b => unscale (v b) i) p :=
    ((contDiffAt_pi.mp hv) i).mul contDiffAt_const
  have ht := t_smooth hs hv hn
  have hh := ht.sqrt (div_pos hm hn).ne'
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i
  · exact ht.mul (hc 0)
  · exact ht.mul (hc 1)
  · exact ht.mul (hc 2)
  · exact hh.mul (contDiffAt_const.sub ((ht.mul (hc 3)).mul contDiffAt_const))
  · exact hh.mul (contDiffAt_const.add ((ht.mul (hc 3)).mul contDiffAt_const))

theorem residual_smooth (hu : Host u) (hf : Graph (residual u) f) (hs : μ ∈ positive) :
    ContDiffAt ℝ ⊤ (fun z : ℝ × V => residual u z.1 z.2) (μ,f μ) := by
  have hp : ContDiffAt ℝ ⊤ Prod.fst (μ,f μ) := by fun_prop
  have hx : ContDiffAt ℝ ⊤ Prod.snd (μ,f μ) := by fun_prop
  have hn := nu_pos hf (included hs)
  have ht := t_smooth hp hx hn
  have hh : 0 < t μ (f μ) := div_pos hs.1 hn
  have hc := chart_smooth u hp hx hs.1 hn
  have hq := q_smooth hp hc (exchanged hu hf hs)
  have hr := reflect.contDiff.contDiffAt.comp _ hc
  have ho : ContDiffAt ℝ ⊤ (fun z : ℝ × V => ordinary u z.1 z.2) (μ,f μ) := by
    refine contDiffAt_pi.mpr fun i => ?_
    have hg := (contDiffAt_pi.mp hq i).sub (contDiffAt_pi.mp hr i)
    simp only [ordinary]
    by_cases hi : i.val < 3
    · simp only [hi,↓reduceIte]
      exact hg.div ht hh.ne'
    · simp only [hi,↓reduceIte]
      exact hg.div ((ht.sqrt hh.ne').pow 3) (pow_ne_zero _ (Real.sqrt_pos.mpr hh).ne')
  apply ho.congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually_ne hs.1.ne'] with z hz
  simp [residual,show z.1 ≠ 0 from hz]

/-- A local analytic extension at every positive point. This includes
the right endpoint and all internal patch boundaries. -/
theorem analytic (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f)
    (hs : μ ∈ positive) :
    ∃ z : ℝ → V, z μ = branch u f μ ∧ AnalyticAt ℝ z μ ∧
      z =ᶠ[𝓝[corridor] μ] branch u f ∧ ∀ᶠ b in 𝓝 μ,
        BranchChart.q (model u b) (z b) = reflect (z b) ∧ 0 < projection u (z b) := by
  obtain ⟨g,he,ha,hg,hr⟩ := extend hi hf (included hs) (residual_smooth hu hf hs)
  have hn : 0 < ν (g μ) := he.symm ▸ nu_pos hf (included hs)
  refine ⟨branch u g,by rw [branch,he]; rfl,?_,?_,?_⟩
  · exact (chart_smooth u contDiffAt_id ha.contDiffAt hs.1 hn).analyticAt
  · filter_upwards [hg] with b hb using congrArg (chart u b) hb
  · have hc : ContinuousAt (fun b => ν (g b)) μ :=
      ((continuous_apply 4).continuousAt.comp ha.continuousAt).mul continuousAt_const
    filter_upwards [hr,continuousAt_const.eventually_lt hc hn,
      continuousAt_const.eventually_lt continuousAt_id hs.1] with b hb hv hm
    refine ⟨(equivalent hm hv).mp hb,?_⟩
    rw [branch,projection_chart hu]
    exact Real.sqrt_pos.mpr (div_pos hm hv)

theorem smooth (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    ContDiffOn ℝ ⊤ (branch u f) positive := by
  intro μ hs
  obtain ⟨z,he,ha,hz,_⟩ := analytic hu hi hf hs
  exact ha.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq
    (hz.symm.filter_mono (nhdsWithin_mono _ (fun _ h => included h))) he.symm

end TriOctagon.ABC
