module

public import TriOctagon.D1Border

/-! RD (5)–(6). The positive aligned germ exists analytically on all
three coefficient coordinates. The simple tangent uses zero mean. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology

def alignedSystem (x u : Vec) := u - lin (rhs x u)

theorem aligned_smooth : ContDiff ℝ ⊤ (pack alignedSystem) := by
  refine ContDiff.prodMk (by fun_prop) (contDiff_pi.mpr ?_)
  intro i
  simp only [alignedSystem,Pi.sub_apply,lin,rhs,sigma,NormalForms.sum3]
  fun_prop

theorem aligned_dir (v : Vec) :
    HasDerivAt (fun t : ℝ => alignedSystem 0 (t • v)) v 0 := by
  have hu (i : Site) := (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  have hn (i : Site) : HasDerivAt (fun t : ℝ => rhs 0 (t • v) i) 0 0 := by
    simp only [rhs,Pi.zero_apply,zero_mul,add_zero,zero_sub,Pi.smul_apply,smul_eq_mul]
    convert! (((hu i).pow 2).const_mul 3).neg.sub ((hu i).pow 3) using 1
    norm_num
  have hs : HasDerivAt (fun t : ℝ => sigma (rhs 0 (t • v))) 0 0 := by
    simpa [sigma] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hn i)
  apply hasDerivAt_pi.mpr
  intro i
  convert! (hu i).sub ((((hn i).const_mul 2).div_const 5).add (hs.div_const 30)) using 1
  simp

theorem aligned_germ : ∃ y, Germ alignedSystem 0 y := by
  refine local_root ?_ aligned_smooth.contDiffAt (pack_inj aligned_smooth.contDiffAt ?_)
  · funext i
    simp [alignedSystem,lin,rhs,sigma]
  · intro y hd
    exact (aligned_dir y).unique hd

theorem aligned_from_root {x u : Vec} (hu : ‖u‖ < 1) (he : lin (rhs x u) = u) :
    aligned x (1+u) := by
  have hs : sigma u = sigma (rhs x u)/2 := by
    have hg := congrArg sigma he
    rw [← hg]
    simp only [sigma,NormalForms.sum3,lin]
    ring
  have hv : sigma (1+u) = 3+sigma u := by
    simp only [sigma,NormalForms.sum3,Pi.add_apply,Pi.one_apply]
    ring
  intro i
  rw [hv,Pi.add_apply,Pi.one_apply]
  refine ⟨by linarith [abs_le.mp (coord u i)],?_⟩
  have ht := congrFun he i
  rw [lin,rhs] at ht
  linarith only [hs,ht]

theorem aligned_estimate {x u : Vec} (hx : ‖x‖ ≤ 1/10) (hc : centered x)
    (hu : ‖u‖ ≤ ‖x‖) (he : lin (rhs x u) = u) :
    ‖u - (2/5:ℝ) • x‖ ≤ 3*‖x‖^2 := by
  have hdiff : u - (2/5:ℝ) • x = lin (rhs x u - x) := by
    calc
      _ = lin (rhs x u) - (2/5:ℝ) • x := by rw [he]
      _ = _ := by
        funext i
        simp only [Pi.sub_apply,lin,sigma,Finset.sum_sub_distrib,Pi.smul_apply,smul_eq_mul]
        unfold centered at hc
        rw [hc]
        ring
  rw [hdiff]
  apply (lin_bound _).trans
  have hm : ‖rhs x u - x‖ ≤ 6*‖x‖^2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have ha := coord x i
    have hb := (coord u i).trans hu
    have hv : |x i*u i| ≤ ‖x‖^2 := by
      rw [abs_mul,sq]
      exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    have hw : |u i|^2 ≤ ‖x‖^2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have ht : |u i^3| ≤ ‖x‖^2 := by
      rw [abs_pow,pow_succ]
      exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith : |u i| ≤ 1)).trans hw
    rw [sq_abs] at hw
    simp only [Pi.sub_apply,rhs,Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp hv,abs_le.mp ht,sq_nonneg (u i),sq_nonneg ‖x‖]
  linarith

theorem analytic_profile :
    ∃ r : Vec → Vec, r 0 = 1 ∧ AnalyticAt ℝ r 0 ∧
      ∀ᶠ x in 𝓝 (0:Vec), aligned x (r x) ∧ AnalyticAt ℝ r x ∧
      (centered x → ‖r x - 1 - (2/5:ℝ) • x‖ ≤ 3*‖x‖^2) := by
  obtain ⟨y,hz,ha,_,hs⟩ := aligned_germ
  have hc : AnalyticAt ℝ (fun x => (1:Vec) + y x) 0 := analyticAt_const.add ha
  have ht : Tendsto y (𝓝 0) (𝓝 0) := by simpa only [hz] using ha.continuousAt.tendsto
  refine ⟨fun x => 1+y x,by simp [hz],hc,?_⟩
  filter_upwards [hs,hc.eventually_analyticAt,ht.eventually (Metric.ball_mem_nhds _ one_pos),
    Metric.ball_mem_nhds (0:Vec) (by norm_num : (0:ℝ) < 1/10)] with x he hu hy hsmall
  have heq := (sub_eq_zero.mp he).symm
  have hax := aligned_from_root (by simpa using hy) heq
  refine ⟨hax,hu,?_⟩
  intro hcent
  have hx : ‖x‖ ≤ 1/10 := le_of_lt (by simpa using hsmall)
  obtain ⟨u,hu',he'⟩ := branch_root hx
  have hv := aligned_unique hax (aligned_from_root (by linarith) he')
  rw [hv,add_sub_cancel_left]
  exact aligned_estimate hx hcent hu' he'

end TriOctagon.D1
