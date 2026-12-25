module

public import TriOctagon.M2Partials
public import TriOctagon.M2Window

/-! Project the actual quotient after each step, then re-embed on
the same quadratic trace. The parameter remains fixed during iteration.
No invariance of this trace in the full five-dimensional chart is assumed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Set Filter Topology
variable {x : U}

theorem base_speed (h : Host x) (fx : Mu x x = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ),
      |speed x (0,t) - (-1+3*val x c*t^2)| ≤ C*t^4 := by
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  obtain ⟨C,hC⟩ := slope_remainder h fx 0
  have he : signal x 0 = projectedMap x 0 := by funext t; simp [signal,projectedMap]
  refine ⟨|C|,abs_nonneg _,?_⟩
  filter_upwards [ht.eventually (fixed_derivatives h fx),hC] with t hd ha
  rw [he,hd.1.deriv,mul_zero,sub_zero,show |t|^4 = t^4 by
    rw [← abs_pow,abs_of_nonneg (by positivity)]] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

theorem speed_error (h : Host x) (fx : Mu x x = x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), 0 ≤ p.1 →
      |speed x p - speed x (0,p.2) - (-9 * val x m₁)*p.1| ≤ K*(p.1^2+p.2^4) := by
  obtain ⟨K,hK,hb⟩ := mixed_error h fx
  obtain ⟨δ,hδ,hd⟩ := rectangle (hb.and (fixed_derivatives h fx))
  refine ⟨2*K,by positivity,Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩⟩
  rintro ⟨μ,t⟩ hp hm
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] at hp
  change 0 ≤ μ at hm
  change |speed x (μ,t) - speed x (0,t) - _*μ| ≤ 2*K*(μ^2+t^4)
  rcases hm.eq_or_lt with he|he
  · subst μ
    simp only [sub_self,mul_zero,abs_zero]
    positivity
  have hv (u : ℝ) (hu : u ∈ Icc 0 μ) := hd u t
    (by rw [abs_of_nonneg hu.1]; exact hu.2.trans_lt ((le_abs_self μ).trans_lt hp.1)) hp.2
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope
    (fun u => speed x (u,t)) (fun u => mixed x (u,t)) he
    (fun u h' => (hv u h').2.2.continuousAt.continuousWithinAt)
    (fun u h' => (hv u (Ioo_subset_Icc_self h')).2.2)
  rw [sub_zero,eq_div_iff he.ne'] at hu'
  have ha := (hv u (Ioo_subset_Icc_self hu)).1
  change |mixed x (u,t) - (-9 * val x m₁)| ≤ K*(|u|+t^2) at ha
  rw [abs_of_pos hu.1] at ha
  rw [← hu',← sub_mul,abs_mul,abs_of_pos he]
  refine (mul_le_mul_of_nonneg_right ha hm).trans ?_
  rw [mul_assoc,mul_comm 2 K,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hK
  nlinarith [sq_nonneg (μ-t^2),mul_le_mul_of_nonneg_right hu.2.le hm,sq_nonneg (t^2)]

theorem box_error (h : Host x) (fx : Mu x x = x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), 0 ≤ p.1 → 0 ≤ p.2 →
      DifferentiableAt ℝ (projectedMap x p.1) p.2 ∧
      |deriv (projectedMap x p.1) p.2 - (-1-9*val x m₁*p.1+3*val x c*p.2^2)|
        ≤ K*(p.1^2+p.2^4) := by
  obtain ⟨C,hC,hb⟩ := base_speed h fx
  obtain ⟨K,hK,hm⟩ := speed_error h fx
  have ht : Tendsto Prod.snd (𝓝 ((0:ℝ),(0:ℝ))) (𝓝 (0:ℝ)) := continuousAt_snd
  refine ⟨K+C,by positivity,?_⟩
  filter_upwards [ht.eventually hb,hm,fixed_derivatives h fx] with p h₁ h₂ hd hp _
  refine ⟨hd.1.differentiableAt,?_⟩
  rw [hd.1.deriv,show speed x p - (-1-9*val x m₁*p.1+3*val x c*p.2^2) =
    (speed x p - speed x (0,p.2) - (-9 * val x m₁)*p.1) +
    (speed x (0,p.2) - (-1+3*val x c*p.2^2)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (h₂ hp) h₁).trans ?_)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hC)

theorem projected_normal (h : Host x) (fx : Mu x x = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      Flip.Normal (projectedMap x μ) (val x c) (9*val x m₁*μ) (C*μ^2) := by
  obtain ⟨K,hK,hb⟩ := box_error h fx
  exact normal_from_box (lt_trans (by norm_num) (coefficient_real h).2.2.1)
    (mul_pos (by norm_num) ((order h).1.trans (order h).2.1)) hK (projected_odd x) hb

theorem projected_cycle (h : Host x) (fx : Mu x x = x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0, let f := projectedMap x μ
      ∃ a > 0, f a = -a ∧ f (-a) = a ∧
        |a^2 - 9*val x m₁*μ/val x c| ≤ C*μ^2/val x c ∧ ∃ ρ : ℝ,
        HasDerivAt (f ∘ f) ρ a ∧ 0 < ρ ∧ ρ < 1 ∧
        |ρ-(1-4*(9*val x m₁)*μ)| ≤ (8*C+9*(9*val x m₁)^2)*μ^2 ∧
        ∀ᶠ y in 𝓝 a, Tendsto (fun n : ℕ => (f ∘ f)^[n] y) atTop (𝓝 a) := by
  obtain ⟨C,hC,hf⟩ := projected_normal h fx
  exact ⟨C,hC,reduced h hC hf⟩

end TriOctagon.M2Series
