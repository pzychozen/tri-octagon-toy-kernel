module

public import TriOctagon.M2Parity
public import TriOctagon.M2Slide

/-! Recover the derivative at a fixed parameter. Two conjugate points
are on the same quadratic trace with opposite amplitudes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
variable {x : U}

def projectedMap (x : U) (μ t : ℝ) := read x (joint x (μ,trace x w t))
def speed (x : U) (p : ℝ × ℝ) := fderiv ℝ (shifted x) p (0,1) - 1

theorem trace_mirror (x : U) (t : ℝ) : trace x w (-t) = Strip.reflect (trace x w t) := by
  funext i
  fin_cases i <;> norm_num [trace,BranchChart.reflect_coord]

theorem projected_odd (x : U) (μ t : ℝ) : projectedMap x μ (-t) = -projectedMap x μ t := by
  unfold projectedMap joint
  rw [trace_mirror,BranchChart.equivariant]
  norm_num [read,BranchChart.reflect_coord]
  ring

theorem mixed_even (h : Host x) (fx : Mu x x = x) :
    ∀ᶠ t in 𝓝 (0:ℝ), mixed x (0,-t) = mixed x (0,t) := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv : Tendsto (fun t : ℝ => ((0:ℝ),-t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds (by simpa using
      (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg)
  have ha := ht.eventually (slopes h fx)
  have hb := hv.eventually (slopes h fx)
  let g := fun t : ℝ => slide x (0,t)
  have he : (fun t => g (-t)) =ᶠ[𝓝 0] -g := by
    filter_upwards [ha,hb] with t hp hq
    have hs : (fun μ => shifted x (μ,-t)) = -(fun μ => shifted x (μ,t)) := by
      funext μ
      change projectedMap x μ (-t) + -t = -(projectedMap x μ t + t)
      rw [projected_odd]; ring
    change slide x (0,-t) = -slide x (0,t)
    rw [← hq.1.deriv,← hp.1.deriv,hs,deriv.neg]
  filter_upwards [ha,hb,he.deriv] with t hp hq hd
  rw [deriv_comp_neg,deriv.neg] at hd
  exact hq.2.deriv.symm.trans ((neg_injective hd).trans hp.2.deriv)

theorem mixed_error (h : Host x) (fx : Mu x x = x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)),
      |mixed x p - (-9 * val x m₁)| ≤ K*(|p.1|+p.2^2) := by
  have hg : ContDiffAt ℝ ⊤ (mixed x) (0,0) :=
    ((smooth_slide h fx).fderiv_right (m:=⊤) le_top).clm_apply contDiffAt_const
  rw [← mixed_origin h fx]
  exact even_joint hg.analyticAt (mixed_even h fx)

theorem fixed_derivatives (h : Host x) (fx : Mu x x = x) :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), HasDerivAt (projectedMap x p.1) (speed x p) p.2 ∧
      HasDerivAt (fun μ => speed x (μ,p.2)) (mixed x p) p.1 := by
  filter_upwards [(shifted_analytic h fx).eventually_analyticAt] with p hp
  obtain ⟨μ,t⟩ := p
  have hh := hp.fderiv.differentiableAt.hasFDerivAt
  have hi := (hasDerivAt_id' μ).prodMk (hasDerivAt_const μ t)
  have hj := (hasDerivAt_const t μ).prodMk (hasDerivAt_id' t)
  constructor
  · have he : projectedMap x μ = fun s => shifted x (μ,s) - s := by
      funext s; exact (add_sub_cancel_right (projectedMap x μ s) s).symm
    change HasDerivAt (projectedMap x μ) _ _
    rw [he]
    exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt t hj).sub (hasDerivAt_id' t)
  · have ha := (hh.comp_hasDerivAt μ hi).clm_apply (hasDerivAt_const μ ((0:ℝ),(1:ℝ)))
    have hb := (hh.comp_hasDerivAt t hj).clm_apply (hasDerivAt_const t ((1:ℝ),(0:ℝ)))
    simp only [map_zero,add_zero] at ha hb
    have hs := hp.contDiffAt.isSymmSndFDerivAt_of_omega (1,0) (0,1)
    rw [hs] at ha
    have hd : HasDerivAt (fun s => slide x (μ,s)) (mixed x (μ,t)) t :=
      ((hp.fderiv.contDiffAt (n:=⊤)).clm_apply
        (contDiffAt_const (c:=((1:ℝ),(0:ℝ))))).differentiableAt (by simp)
        |>.hasFDerivAt.comp_hasDerivAt t hj
    rw [hb.unique hd] at ha
    exact ha.sub_const 1

end TriOctagon.M2Series
