module

public import TriOctagon.M2Germ
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A joint estimate with parabolic scaling. Evenness improves the
ordinary Lipschitz estimate on the amplitude axis by one power. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open Filter Topology

theorem even_square {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), g (-t) = g t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 (0:ℝ), |g t - g 0| ≤ K*t^2 := by
  have hEq : (fun t => g (-t)) =ᶠ[𝓝 0] g := he
  have hd := hEq.deriv_eq
  rw [deriv_comp_neg,neg_zero] at hd
  have hz : dslope g 0 0 = 0 := by rw [dslope_same]; linarith
  obtain ⟨K,hK⟩ := Bound.of_limit ((hg.dslope 0).dslope 0).continuousAt.tendsto
  refine ⟨|K|,abs_nonneg _,?_⟩
  filter_upwards [hK] with t ht
  have ht₁ := sub_smul_dslope g 0 t
  have ht₂ := sub_smul_dslope (dslope g 0) 0 t
  simp only [smul_eq_mul,sub_zero,hz] at ht₁ ht₂
  rw [← ht₁,← ht₂,← mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg t),mul_comm]
  exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _)) (sq_nonneg _)

theorem even_joint {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g (0,0))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), g (0,-t) = g (0,t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)),
      |g p - g (0,0)| ≤ K*(|p.1|+p.2^2) := by
  obtain ⟨C,hC,hb⟩ := even_square (g:=fun t => g (0,t))
    (hg.comp (show AnalyticAt ℝ (fun t : ℝ => ((0:ℝ),t)) 0 from (show ContDiff ℝ ⊤ (fun t : ℝ => ((0:ℝ),t)) by fun_prop).contDiffAt.analyticAt)) he
  obtain ⟨L,s,hs,hl⟩ := (hg.contDiffAt (n:=1)).exists_lipschitzOnWith
  have ht : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 (0:ℝ)) := continuousAt_snd
  have hr : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (𝓝 (0,0)) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds ht
  refine ⟨L+C,by positivity,?_⟩
  filter_upwards [hs,hr.eventually hs,ht.eventually hb] with p hp hq ha
  have h := hl.dist_le_mul p hp (0,p.2) hq
  rw [Prod.dist_eq,dist_self,Real.dist_eq,Real.dist_eq,sub_zero,max_eq_left (abs_nonneg _)] at h
  refine (abs_sub_le (g p) (g (0,p.2)) (g (0,0))).trans ?_
  apply (add_le_add h ha).trans
  nlinarith [mul_nonneg hC (abs_nonneg p.1),
    mul_nonneg (show 0 ≤ (L:ℝ) by positivity) (sq_nonneg p.2)]

end TriOctagon.M2Series
