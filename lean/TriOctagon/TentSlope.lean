module
public import TriOctagon.TentMetric
public import Mathlib.Analysis.Calculus.Deriv.Abs

/-! Derivative of a finite tent under circle translations, in L². -/
@[expose] public section
noncomputable section
namespace TriOctagon.TentMetric
open PeriodicExchange MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)] {ε : ℝ}

def shifted (ε : ℝ) (s x : AddCircle L) (h : ℝ) := tent ε s (x + (h : AddCircle L))

def diff (ε : ℝ) (s : AddCircle L) (h : ℝ) (x : AddCircle L) :=
  h⁻¹ * (shifted ε s x h - tent ε s x)

theorem slope_bound (s : AddCircle L) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ x, ‖diff ε s h x‖ ≤ 1/ε^2 := by
  have hL : 0 < L := Fact.out
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (show -(L/2) < 0 by linarith)
      (show 0 < L/2 by linarith))] with h hn ht x
  have hp : 0 < |h| := abs_pos.mpr hn
  let u := dist (x + (h : AddCircle L)) s
  let v := dist x s
  have hab : |u-v| ≤ |h| := (abs_dist_sub_le _ _ _).trans_eq (radius x (abs_lt.mpr ht).le)
  have hb : |max (1-u/ε) 0 - max (1-v/ε) 0| ≤ |h|/ε := by
    apply abs_le.mpr
    have ha := (abs_le.mp hab)
    have h₁ := div_le_div_of_nonneg_right ha.1 he.le
    have h₂ := div_le_div_of_nonneg_right ha.2 he.le
    rw [neg_div,sub_div] at h₁
    rw [sub_div] at h₂
    simp only [max_def]
    split_ifs <;> constructor <;>
      linarith [div_pos hp he]
  change |h⁻¹ * (ε⁻¹ * max (1-u/ε) 0 - ε⁻¹ * max (1-v/ε) 0)| ≤ _
  rw [← mul_sub,abs_mul,abs_inv,abs_mul,abs_inv,abs_of_pos he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans_eq (by field_simp)

omit [Fact (0 < L)] in
theorem outside_slope (s x : AddCircle L) (he : 0 < ε) (h : ε < dist x s) :
    HasDerivAt (shifted ε s x) 0 0 := by
  have hc : Continuous (fun t : ℝ => dist (x + (t : AddCircle L)) s) := by fun_prop
  apply (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (by simpa using h))] with t ht
  have hn : 1 - dist (x + (t : AddCircle L)) s / ε ≤ 0 :=
    sub_nonpos.mpr ((one_le_div he).mpr (le_of_lt ht))
  simp only [shifted,tent,ContinuousMap.coe_mk,max_eq_right hn,mul_zero]

theorem avoid (s : AddCircle L) : ∀ᵐ x : AddCircle L, x ≠ s := by
  exact (compl_mem_ae_iff.mpr (measure_singleton (μ:=volume) s))

theorem slope_ae (s : AddCircle L) (he : 0 < ε) (hl : ε < L/2) :
    ∀ᵐ x, DifferentiableAt ℝ (shifted ε s x) 0 := by
  filter_upwards [avoid s,avoid (s + (ε : AddCircle L)),
    avoid (s + ((-ε : ℝ) : AddCircle L))] with x h0 hp hm
  by_cases h : ε < dist x s
  · exact (outside_slope s x he h).differentiableAt
  let a := AddCircle.equivIoc L (-(L/2)) (x-s)
  have hax : s + (a.val : AddCircle L) = x := by
    rw [show (a.val : AddCircle L) = x-s from AddCircle.coe_equivIoc]
    abel

  have ha : dist x s = |a.val| := by
    rw [← hax]
    exact radius s (abs_le.mpr ⟨a.property.1.le, by linarith [a.property.2]⟩)
  have hz : a.val ≠ 0 := by intro hz; apply h0; simpa [hz] using hax.symm
  have hab : |a.val| < ε := by
    refine lt_of_le_of_ne (by linarith) ?_
    intro hh
    rcases le_total 0 a.val with h1|h1
    · rw [abs_of_nonneg h1] at hh
      exact hp (by rw [← hh,hax])
    · rw [abs_of_nonpos h1] at hh
      exact hm (by rw [← hh,neg_neg,hax])
  have hd : DifferentiableAt ℝ (fun t : ℝ => ε⁻¹ * (1 - |a.val + t| / ε)) 0 :=
    (differentiableAt_const _).mul ((differentiableAt_const _).sub
      (((differentiableAt_id.const_add a.val).abs (by simpa using hz)).div_const _))
  apply hd.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => |a.val + t|) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (by simpa using hab))] with t ht
  have hr : dist (x + (t : AddCircle L)) s = |a.val + t| := by
    rw [← hax,add_assoc,← AddCircle.coe_add]
    exact radius s ((lt_trans ht hl).le)
  have hn : 0 ≤ 1 - |a.val + t| / ε := sub_nonneg.mpr ((div_le_one he).mpr (le_of_lt ht))
  simp only [shifted,tent,ContinuousMap.coe_mk,hr,max_eq_left hn]

set_option maxHeartbeats 640000 in
theorem derivative_exists (s : AddCircle L) (he : 0 < ε) (hl : ε < L/2) :
    ∃ v : Field L, HasDerivAt (fun h => slide h (profile ε s)) v 0 ∧
      supported s ε v ∧ ‖v‖^2 ≤ 2/ε^3 := by
  let D (x : AddCircle L) := deriv (shifted ε s x) 0
  have hd : ∀ᵐ x, Tendsto (fun h => diff ε s h x) (𝓝[≠] (0:ℝ)) (𝓝 (D x)) := by
    filter_upwards [slope_ae s he hl] with x hx
    simpa [D,diff,shifted] using (hasDerivAt_iff_tendsto_slope_zero.mp hx.hasDerivAt)
  have hm : AEStronglyMeasurable D volume := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℝ)) (f:=diff ε s) (fun h => ?_) hd
    have hc : Continuous (diff ε s h) := by unfold diff shifted; fun_prop
    exact hc.aestronglyMeasurable
  have hb : ∀ᵐ x, ‖D x‖ ≤ 1/ε^2 := by
    filter_upwards [hd] with x hx
    exact le_of_tendsto hx.norm ((slope_bound s he).mono (fun _ h => h x))
  have hi : MemLp D 2 := MemLp.of_bound hm _ hb
  let v := hi.toLp D
  have hv : ∀ᵐ x, v x = D x := hi.coeFn_toLp
  have hs : supported s ε v := by
    filter_upwards [hv] with x hx ht
    rw [hx]
    exact (outside_slope s x he ht).deriv
  refine ⟨v,?_,hs,?_⟩
  · let W (h : ℝ) := h⁻¹ • (slide h (profile ε s) - profile ε s) - v
    let G (h : ℝ) (x : AddCircle L) := (diff ε s h x - D x)^2
    have hG (h : ℝ) : AEStronglyMeasurable (G h) volume := by
      have hc : Continuous (diff ε s h) := by unfold diff shifted; fun_prop
      exact (hc.aestronglyMeasurable.sub hm).pow 2
    have hb' : ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ᵐ x, ‖G h x‖ ≤ (1/ε^2+1/ε^2)^2 := by
      filter_upwards [slope_bound s he] with h hh
      filter_upwards [hb] with x hx
      unfold G
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hh x) hx)) _
    have ht := tendsto_integral_filter_of_dominated_convergence (fun _ => (1/ε^2+1/ε^2)^2)
      (F:=G) (f:=fun _ => (0:ℝ)) (Eventually.of_forall hG) hb' (integrable_const _) (by
        filter_upwards [hd] with x hx
        simpa [G] using ((hx.sub_const (D x)).pow 2))
    have hw (h : ℝ) : (∫ x, G h x) = ‖W h‖^2 := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      have hp : ∀ᵐ x : AddCircle L, profile ε s x = tent ε s x :=
        ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) volume (tent ε s)
      filter_upwards [hv,hp,(measurePreserving_add_right volume (h:AddCircle L)).quasiMeasurePreserving.ae hp,
        slide_ae h (profile ε s),Lp.coeFn_sub (slide h (profile ε s)) (profile ε s),
        Lp.coeFn_smul h⁻¹ (slide h (profile ε s) - profile ε s),
        Lp.coeFn_sub (h⁻¹ • (slide h (profile ε s) - profile ε s)) v]
        with x hx ha hb hc he' ht' hs'
      simp only [G,diff,shifted,W,Real.inner_apply,hs',Pi.sub_apply,ht',Pi.smul_apply,
        smul_eq_mul,he',hc,ha,hb,hx,sq]
    simp only [hw,integral_zero] at ht
    rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
    simpa only [W,sqrt_sq (norm_nonneg _),sqrt_zero,zero_add,slide_zero] using ht.sqrt
  · let A := Metric.closedBall s ε
    have ha : MeasurableSet A := Metric.isClosed_closedBall.measurableSet
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have hi' : Integrable (fun x => ⟪v x,v x⟫) := L2.integrable_inner v v
    apply (integral_mono_ae hi' ((integrable_const ((1/ε^2)^2)).indicator ha) ?_).trans_eq
    · rw [integral_indicator ha,setIntegral_const,smul_eq_mul,Measure.real,
        AddCircle.volume_closedBall,min_eq_right (by linarith),ENNReal.toReal_ofReal (by positivity)]
      field_simp
    · filter_upwards [hv,hb,hs] with x hx hx' hz
      by_cases h : x ∈ A
      · rw [indicator_of_mem h,real_inner_self_eq_norm_sq,hx]
        exact pow_le_pow_left₀ (norm_nonneg _) hx' _
      rw [indicator_of_notMem h,hz (lt_of_not_ge h),inner_zero_left]

end TriOctagon.TentMetric
