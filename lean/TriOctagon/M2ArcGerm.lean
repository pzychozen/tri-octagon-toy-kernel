module

public import TriOctagon.M2Germ
public import TriOctagon.M2Centre

/-! An analytic extension of the signed, divided amplitude residual at
the computed M2 centre. The one-sided parameter derivative exists there. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)

variable {u : U}

def power (i : I) : ℕ := if i.val < 3 then 2 else 3
def numerator (u : U) (i : I) (a : ℝ) :=
  BranchChart.q (model u (arcMu u a)) (arc u a) i - reflect (arc u a) i

theorem numerator_analytic (hu : Host u) (fx : FlipJet.Mu u u = u) (i : I) :
    AnalyticAt ℝ (numerator u i) 0 := by
  have hf : ContDiff ℝ ⊤ (arc u) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> norm_num [arc] <;> fun_prop
  have ht : ContDiff ℝ ⊤ (fun a => (arcMu u a,arc u a)) :=
    ContDiff.prodMk (by unfold arcMu; fun_prop) hf
  have h₀ : arc u 0 = 0 := by funext j; fin_cases j <;> norm_num [arc]
  have hj : ContDiffAt ℝ ⊤ (M2Series.joint u) (arcMu u 0,arc u 0) := by
    rw [h₀,show arcMu u 0 = 0 by simp [arcMu]]
    exact (M2Series.joint_analytic hu fx).contDiffAt
  have hd := (hj.comp 0 ht.contDiffAt).sub (reflect.contDiff.contDiffAt.comp 0 hf.contDiffAt)
  exact ((contDiffAt_pi.mp hd) i).analyticAt

theorem real_order (hu : Host u) (fx : FlipJet.Mu u u = u) (i : Site) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (0:ℝ),
      |(testOutput u a i).re - u i - a^2*unscale (m2 u) (StripGraph.coord i)| ≤ C*|a|^4 := by
  obtain ⟨r,⟨C,hr⟩,H⟩ := arc_real hu fx i
  refine ⟨C,?_⟩
  filter_upwards [hr,H] with a h k
  rw [k,show u i + a^2*unscale (m2 u) (StripGraph.coord i) + a^4*r a - u i -
    a^2*unscale (m2 u) (StripGraph.coord i) = r a*a^4 by ring,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem imag_order (hu : Host u) (fx : FlipJet.Mu u u = u) (b : Bool) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (0:ℝ),
      |BranchChart.dot (BranchChart.basis u b) (fun i => (testOutput u a i).im) -
        -(a*(M2Series.main u b + a^2 * arcY u * M2Series.other u b))| ≤ C*|a|^5 := by
  obtain ⟨C,hC⟩ := (arc_imag hu fx b).remainder
  refine ⟨C,?_⟩
  filter_upwards [hC] with a h
  rw [show -(a*(M2Series.main u b + a^2 * arcY u * M2Series.other u b)) =
    -M2Series.main u b*a + -(arcY u*M2Series.other u b)*a^3 by ring]
  exact h

theorem numerator_order (hu : Host u) (fx : FlipJet.Mu u u = u) (i : I) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝 (0:ℝ), |numerator u i a| ≤ C*|a|^(power i + 2) := by
  simp only [numerator,arc_quotient]
  fin_cases i
  · exact real_order hu fx 0
  · have H := real_order hu fx 1
    rw [show StripGraph.coord 1 = 1 by decide] at H
    exact H
  · have H := real_order hu fx 2
    rw [show StripGraph.coord 2 = 2 by decide] at H
    exact H
  · have H := imag_order hu fx false
    simp only [M2Series.main,M2Series.other,Bool.false_eq_true,↓reduceIte,mul_neg,← sub_eq_add_neg] at H
    exact H
  · exact imag_order hu fx true

theorem divided_germ (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∃ G : ℝ → V, AnalyticAt ℝ G 0 ∧ ∀ a, dividedArc u a = a^2 • G a := by
  have h (i : I) : ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ a, numerator u i a = a^(power i + 2) * g a := by
    obtain ⟨C,hC⟩ := numerator_order hu fx i
    exact M2Series.analytic_factor _ (numerator_analytic hu fx i)
      (hC.filter_mono nhdsWithin_le_nhds)
  choose g hg he using h
  refine ⟨fun a i => g i a,?_,?_⟩
  · have H : ContDiffAt ℝ ⊤ (fun a i => g i a) 0 :=
      contDiffAt_pi.mpr fun i => (hg i).contDiffAt
    exact H.analyticAt
  · intro a
    funext i
    have hd : (if i.val < 3 then a^2 else a^3) = a^power i := by unfold power; split <;> rfl
    change numerator u i a / (if i.val < 3 then a^2 else a^3) = a^2*g i a
    rw [hd,he,pow_add]
    by_cases ha : a = 0
    · simp [ha]
    field_simp

theorem divided_analytic (hu : Host u) (fx : FlipJet.Mu u u = u) :
    AnalyticAt ℝ (dividedArc u) 0 := by
  obtain ⟨G,hG,he⟩ := divided_germ hu fx
  rw [show dividedArc u = fun a => a^2 • G a from funext he]
  exact (analyticAt_id.pow 2).smul hG

theorem centre_right_derivative (hu : Host u) (fx : FlipJet.Mu u u = u) :
    ∃ D : V, HasDerivWithinAt (fun μ => residual u μ (m2 u)) D (Set.Ici 0) 0 := by
  obtain ⟨G,hG,he⟩ := divided_germ hu fx
  refine ⟨(ν (m2 u))⁻¹ • G 0,hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  have hd : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by ext b; simp
  rw [hd]
  have hs := hG.continuousAt.tendsto.comp ((amplitude_tendsto hu).mono_right nhdsWithin_le_nhds)
  apply ((tendsto_const_nhds (x:=(ν (m2 u))⁻¹)).smul hs).congr'
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  have hp : 0 < μ := hμ
  have h₀ : residual u 0 (m2 u) = 0 := by simp [residual,solved hu]
  have ht : 0 < t μ (m2 u) := div_pos hp (centre_nu hu)
  rw [Function.comp_apply,slope_def_module,h₀,sub_zero,sub_zero,← arc_convert hu hp,he,
    Real.sq_sqrt ht.le,smul_smul]
  have hc : μ⁻¹ * t μ (m2 u) = (ν (m2 u))⁻¹ := by
    rw [t,div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  rw [hc]

end TriOctagon.ABC
