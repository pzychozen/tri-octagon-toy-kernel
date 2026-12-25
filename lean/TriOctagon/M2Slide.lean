module

public import TriOctagon.M2Germ
public import TriOctagon.FlipResult
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Uniform slope of the scalar amplitude residual in the independent parameter. -/

@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Strip (V)

variable {x : U}

def shifted (x : U) (p : ℝ × ℝ) := read x (joint x (p.1,trace x w p.2)) + p.2

theorem shifted_analytic (h : Host x) (fx : Mu x x = x) :
    AnalyticAt ℝ (shifted x) (0,0) := by
  let f (p : ℝ × ℝ) := (p.1,trace x w p.2)
  have hz : f (0,0) = (0,0) := by
    exact Prod.ext rfl (by change trace x w 0 = 0; funext i; fin_cases i <;> norm_num [trace])
  have hf : ContDiff ℝ ⊤ f := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr fun i => ?_)
    fin_cases i <;> norm_num [trace] <;> fun_prop
  have hj : ContDiffAt ℝ ⊤ (joint x) (f (0,0)) := by
    rw [hz]
    exact (joint_analytic h fx).contDiffAt
  have hr : ContDiff ℝ ⊤ (read x) := by unfold read; fun_prop
  exact ((hr.contDiffAt.comp _ (hj.comp (0,0) hf.contDiffAt)).add
    contDiff_snd.contDiffAt).analyticAt

theorem shifted_zero (x : U) (μ : ℝ) : shifted x (μ,0) = 0 := by
  have hz : trace x w 0 = 0 := by funext i; fin_cases i <;> norm_num [trace]
  let p := Alternating.paper x (val x m₁) μ
  have he := BranchChart.equivariant p 0
  rw [map_zero] at he
  have h₃ := congrFun he 3
  have h₄ := congrFun he 4
  norm_num [BranchChart.reflect_coord] at h₃ h₄
  have a : BranchChart.q p 0 3 = 0 := by linarith
  have b : BranchChart.q p 0 4 = 0 := by linarith
  change read x (BranchChart.q p (trace x w 0)) + 0 = _
  rw [hz,read,a,b]
  ring

def slide (x : U) (p : ℝ × ℝ) := fderiv ℝ (shifted x) p (1,0)
def mixed (x : U) (p : ℝ × ℝ) := fderiv ℝ (slide x) p (0,1)

theorem smooth_slide (h : Host x) (fx : Mu x x = x) : ContDiffAt ℝ ⊤ (slide x) (0,0) :=
  ((shifted_analytic h fx).fderiv.contDiffAt).clm_apply contDiffAt_const

theorem mixed_continuous (h : Host x) (fx : Mu x x = x) :
    ContinuousAt (mixed x) (0,0) :=
  (((smooth_slide h fx).fderiv_right (m:=⊤) le_top).clm_apply contDiffAt_const).continuousAt

def HasSlopes (x : U) (p : ℝ × ℝ) :=
  HasDerivAt (fun μ => shifted x (μ,p.2)) (slide x p) p.1 ∧
  HasDerivAt (fun t => slide x (p.1,t)) (mixed x p) p.2

theorem slopes (h : Host x) (fx : Mu x x = x) :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), HasSlopes x p := by
  filter_upwards [(((shifted_analytic h fx).contDiffAt (n:=⊤)).eventually (by simp)),
    ((smooth_slide h fx).eventually (by simp))] with p hp hq
  obtain ⟨μ,t⟩ := p
  exact ⟨(hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun z => (z,t)) (l:=shifted x) μ
      ((hasDerivAt_id' μ).prodMk (hasDerivAt_const μ t)),
    (hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f:=fun z => (μ,z)) (l:=slide x) t
      ((hasDerivAt_const t μ).prodMk (hasDerivAt_id' t))⟩

theorem rectangle {P : ℝ × ℝ → Prop} (hp : ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), P p) :
    ∃ δ > (0:ℝ), ∀ μ t : ℝ, |μ| < δ → |t| < δ → P (μ,t) := by
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hp
  refine ⟨δ,hδ,fun μ t hm ht => hd ?_⟩
  simpa only [Prod.dist_eq,Real.dist_eq,sub_zero] using (max_lt hm ht)

theorem across_t {μ t : ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Set.Icc 0 t, HasSlopes x (μ,s)) :
    ∃ y ∈ Set.Ioo 0 t, mixed x (μ,y) = slide x (μ,t) / t := by
  have h0 := (hd 0 ⟨le_rfl,ht.le⟩).1
  have hz : slide x (μ,0) = 0 := by
    have he : (fun z => shifted x (z,(0:ℝ))) = fun _ : ℝ => 0 := funext (shifted_zero x)
    exact h0.unique (he.symm ▸ hasDerivAt_const μ (0:ℝ))
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope (fun s => slide x (μ,s))
    (fun s => mixed x (μ,s)) ht
    (fun s hs => (hd s hs).2.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ioo_subset_Icc_self hs)).2)
  exact ⟨y,hy,by simpa only [hz,sub_zero] using he⟩

def ratio (x : U) (t : ℝ) := (shifted x (t^2,t) - shifted x (0,t)) / t^3

theorem across_square {t : ℝ} (ht : 0 < t)
    (hd : ∀ μ ∈ Set.Icc 0 (t^2), ∀ s ∈ Set.Icc 0 t, HasSlopes x (μ,s)) :
    ∃ μ ∈ Set.Ioo 0 (t^2), ∃ y ∈ Set.Ioo 0 t, mixed x (μ,y) = ratio x t := by
  have hz : t ∈ Set.Icc 0 t := ⟨ht.le,le_rfl⟩
  obtain ⟨μ,hμ,he⟩ := exists_hasDerivAt_eq_slope (fun p => shifted x (p,t))
    (fun p => slide x (p,t)) (sq_pos_of_pos ht)
    (fun p hp => (hd p hp t hz).1.continuousAt.continuousWithinAt)
    (fun p hp => (hd p (Set.Ioo_subset_Icc_self hp) t hz).1)
  obtain ⟨y,hy,hc⟩ := across_t ht (hd μ (Set.Ioo_subset_Icc_self hμ))
  refine ⟨μ,hμ,y,hy,?_⟩
  rw [hc,he,ratio,sub_zero]
  ring

theorem mixed_limit (h : Host x) (fx : Mu x x = x) :
    Tendsto (ratio x) (𝓝[>] 0) (𝓝 (mixed x (0,0))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := (mixed_continuous h fx).tendsto.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ,hδ,hd⟩ := rectangle ((slopes h fx).and he)
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < δ := (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t^2 < δ := by
    have ht : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t^2) 0 := by fun_prop
      simpa using (hc.continuousWithinAt (s:=Set.Ioi 0)).tendsto
    exact ht.eventually (gt_mem_nhds hδ)
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with t ht ht' ht0
  have hw (μ : ℝ) (hμ : μ ∈ Set.Icc 0 (t^2)) (s : ℝ) (hs : s ∈ Set.Icc 0 t) :=
    hd μ s (by rw [abs_of_nonneg hμ.1]; exact hμ.2.trans_lt ht')
      (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt ht)
  obtain ⟨μ,hμ,s,hs,hv⟩ := across_square (x:=x) (show 0 < t from ht0)
    (fun p hp u hu => (hw p hp u hu).1)
  rw [← hv]
  exact (hw μ (Set.Ioo_subset_Icc_self hμ) s (Set.Ioo_subset_Icc_self hs)).2

theorem ratio_limit (h : Host x) (fx : Mu x x = x) :
    Tendsto (ratio x) (𝓝[>] 0) (𝓝 (-9 * val x m₁)) := by
  obtain ⟨a,ha,he,_⟩ := analytic_germ h fx 1
  obtain ⟨b,hb,hf,_⟩ := analytic_germ h fx 0
  have hr : Tendsto (fun t => -9 * val x m₁ + t^2 * (a t - b t))
      (𝓝[>] (0:ℝ)) (𝓝 (-9 * val x m₁)) := by
    have hc : ContinuousAt (fun t => -9 * val x m₁ + t^2 * (a t - b t)) 0 :=
      continuousAt_const.add ((continuousAt_id.pow 2).mul (ha.continuousAt.sub hb.continuousAt))
    simpa using (hc.continuousWithinAt (s:=Set.Ioi 0)).tendsto
  apply hr.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he₁ : shifted x (t^2,t) = signal x 1 t + t := by simp [shifted,signal]
  have he₀ : shifted x (0,t) = signal x 0 t + t := by simp [shifted,signal]
  rw [ratio,he₁,he₀,he,hf]
  field_simp
  ring

theorem mixed_origin (h : Host x) (fx : Mu x x = x) : mixed x (0,0) = -9 * val x m₁ :=
  tendsto_nhds_unique (mixed_limit h fx) (ratio_limit h fx)

theorem slide_negative (h : Host x) (fx : Mu x x = x) :
    ∀ᶠ p in 𝓝 ((0:ℝ),(0:ℝ)), 0 < p.2 →
      deriv (fun μ => shifted x (μ,p.2)) p.1 ≤ -(9 * val x m₁ / 2) * p.2 := by
  have hm := (order h).1.trans (order h).2.1
  have he : mixed x (0,0) < -(9 * val x m₁ / 2) := by rw [mixed_origin h fx]; linarith
  have hk := (mixed_continuous h fx).tendsto.eventually (gt_mem_nhds he)
  obtain ⟨δ,hδ,hd⟩ := rectangle ((slopes h fx).and hk)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ,hδ,?_⟩
  rintro ⟨μ,t⟩ hr ht
  change 0 < t at ht
  have hq : |μ| < δ ∧ |t| < δ := by
    simpa only [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff] using hr
  have hu (s : ℝ) (hs : s ∈ Set.Icc 0 t) := hd μ s hq.1
    (by rw [abs_of_nonneg hs.1]; exact hs.2.trans_lt (by simpa [abs_of_pos ht] using hq.2))
  obtain ⟨s,hs,hsd⟩ := across_t (x:=x) ht (fun y hy => (hu y hy).1)
  have hl := (hu s (Set.Ioo_subset_Icc_self hs)).2
  change mixed x (μ,s) < _ at hl
  rw [hsd] at hl
  have hμ := (hd μ t hq.1 hq.2).1.1
  rw [hμ.deriv]
  exact (div_lt_iff₀ ht).mp hl |>.le

end TriOctagon.M2Series
