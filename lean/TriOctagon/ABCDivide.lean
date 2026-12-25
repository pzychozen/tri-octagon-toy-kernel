module

public import TriOctagon.Strip
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth division by a coordinate, from one-sided traces on a dense family.

The auxiliary parameter can live in any real normed space. Each division
integrates a derivative over a fixed compact interval. Density identifies
the needed boundary values, without a uniform bound on trace quotients. -/

@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Division
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : ℝ × X → ℝ} {g : X → ℝ} {y : X} {r : ℝ} {S : Set X}

def line (p : ℝ × X) (s : ℝ) : ℝ × X := (s*p.1,p.2)
def rate (F : ℝ × X → ℝ) (p : ℝ × X) (s : ℝ) :=
  fderiv ℝ F (line p s) (1,0)

def divide (F : ℝ × X → ℝ) (p : ℝ × X) :=
  ∫ s in Ioc (0:ℝ) 1, rate F p s

def Smooth (F : ℝ × X → ℝ) (y : X) (r : ℝ) :=
  ∀ p ∈ Metric.ball ((0:ℝ),y) r, ContDiffAt ℝ ∞ F p

omit [NormedSpace ℝ X] in
theorem line_in {p : ℝ × X} (hp : p ∈ Metric.ball ((0:ℝ),y) r) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : line p s ∈ Metric.ball ((0:ℝ),y) r := by
  simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff,line] at hp ⊢
  rw [abs_mul,abs_of_nonneg hs.1]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hp.1,hp.2⟩

theorem rate_smooth (hf : Smooth F y r) {p : ℝ × X}
    (hp : p ∈ Metric.ball ((0:ℝ),y) r) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ ∞ (Function.uncurry (rate F)) (p,s) := by
  have hl : ContDiff ℝ ∞ (Function.uncurry (line (X:=X))) := by
    unfold Function.uncurry line
    fun_prop
  have hd := (hf _ (line_in hp hs)).fderiv_right (m:=∞) (by simp)
  exact (hd.comp (p,s) (f:=Function.uncurry line) hl.contDiffAt).clm_apply
    (contDiffAt_const (c:=(1,0)))

theorem divide_smooth (hf : Smooth F y r) : Smooth (divide F) y r := by
  have hd : ContDiffOn ℝ ∞ (Function.uncurry (rate F))
      (Metric.ball ((0:ℝ),y) r ×ˢ Icc (0:ℝ) 1) :=
    fun p hp => (rate_smooth hf hp.1 hp.2).contDiffWithinAt
  have he := ContDiffOn.parametric_integral (μ:=volume) Metric.isOpen_ball isCompact_Icc
    Ioc_subset_Icc_self hd measure_Ioc_lt_top.ne
  exact fun p hp => he.contDiffAt (Metric.isOpen_ball.mem_nhds hp)

theorem factor (hf : Smooth F y r) {p : ℝ × X}
    (hp : p ∈ Metric.ball ((0:ℝ),y) r) :
    p.1 * divide F p = F p - F (0,p.2) := by
  have hd (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun u => F (line p u)) (p.1 * rate F p s) s := by
    have h : HasDerivAt (line p) (p.1,0) s := by
      simpa only [one_mul] using! ((hasDerivAt_id' s).mul_const p.1).prodMk
        (hasDerivAt_const s p.2)
    have he := ((hf _ (line_in hp hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f:=line p) s h
    have hv : (p.1, (0:X)) = p.1 • ((1:ℝ),(0:X)) := by simp
    rw [hv,map_smul,smul_eq_mul] at he
    exact he
  have hc : ContinuousOn (fun s => p.1 * rate F p s) (Icc (0:ℝ) 1) := by
    intro s hs
    have hl : Continuous (fun s : ℝ => (p,s)) := continuous_const.prodMk continuous_id
    exact (continuousAt_const.mul
      ((rate_smooth hf hp hs).continuousAt.comp (f:=fun s => (p,s)) hl.continuousAt)
      ).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hd s (by simpa only [uIcc_of_le zero_le_one] using hs))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one] at he
  simpa only [divide,line,one_mul,zero_mul,Prod.mk.eta] using he

omit [NormedSpace ℝ X] in
theorem dense_boundary {G : X → ℝ} (hs : Dense S)
    (hu : ∀ z ∈ Metric.ball y r, ContinuousAt G z) (hg : Continuous g)
    (he : ∀ z ∈ Metric.ball y r, z ∈ S → G z = g z) (z : X) (hz : z ∈ Metric.ball y r) :
    G z = g z := by
  by_contra hn
  have h := ((hu z hz).sub hg.continuousAt).eventually_ne (sub_ne_zero.mpr hn)
  obtain ⟨w,hw,hw',ht⟩ := (mem_closure_iff_frequently.mp (hs z)).and_eventually
    ((eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds hz)).and h) |>.exists
  exact ht (sub_eq_zero.mpr (he w hw' hw))

omit [NormedSpace ℝ X] in
theorem in_slice {z : X} (hz : z ∈ Metric.ball y r) :
    ((0:ℝ),z) ∈ Metric.ball ((0:ℝ),y) r := by
  rw [Metric.mem_ball,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  exact hz

omit [NormedSpace ℝ X] in
theorem in_ball {p : ℝ × X} (hp : p ∈ Metric.ball ((0:ℝ),y) r) :
    p.2 ∈ Metric.ball y r := by
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at hp
  exact hp.2

theorem slice_cont (hf : Smooth F y r) {z : X} (hz : z ∈ Metric.ball y r) :
    ContinuousAt (fun w => F (0,w)) z :=
  (hf _ (in_slice hz)).continuousAt.comp (f:=fun w => (0,w))
    (continuousAt_const.prodMk_nhds continuousAt_id)

theorem along (hf : Smooth F y r) {z : X} (hz : z ∈ Metric.ball y r) :
    Tendsto (fun a => F (a,z)) (𝓝[>] 0) (𝓝 (F (0,z))) := by
  have hc : Continuous (fun a : ℝ => (a,z)) := by fun_prop
  exact ((hf _ (in_slice hz)).continuousAt.comp (f:=fun a => (a,z)) hc.continuousAt
    ).continuousWithinAt.tendsto

def result (F : ℝ × X → ℝ) (g : X → ℝ) (n : ℕ) (p : ℝ × X) :=
  if p.1 = 0 then g p.2 else F p / p.1^n

theorem congr {A B : ℝ × X → ℝ} (hb : Smooth B y r)
    (he : ∀ p ∈ Metric.ball ((0:ℝ),y) r, A p = B p) : Smooth A y r := by
  intro p hp
  exact (hb p hp).congr_of_eventuallyEq
    (Eventually.mono (eventually_mem_set.mpr (Metric.isOpen_ball.mem_nhds hp)) he)

theorem removable (n : ℕ) (hf : Smooth F y r) (hs : Dense S) (hg : Continuous g)
    (hl : ∀ z ∈ Metric.ball y r, z ∈ S →
      Tendsto (fun a => F (a,z) / a^n) (𝓝[>] 0) (𝓝 (g z))) :
    Smooth (result F g n) y r := by
  induction n generalizing F with
  | zero =>
    have hz : ∀ z ∈ Metric.ball y r, F (0,z) = g z := by
      apply dense_boundary hs (G:=fun z => F (0,z)) (fun _ h => slice_cont hf h) hg
      intro z h hS
      exact tendsto_nhds_unique (along hf h) (by simpa using hl z h hS)
    apply congr hf
    intro p hp
    by_cases h : p.1 = 0
    · rw [result,ite_eq_left h,← hz _ (in_ball hp),← h]
    · simp [result,h]
  | succ n ih =>
    have hz : ∀ z ∈ Metric.ball y r, F (0,z) = 0 := by
      apply dense_boundary hs (G:=fun z => F (0,z)) (g:=fun _ => 0)
        (fun _ h => slice_cont hf h) continuous_const
      intro z h hS
      have ha : Tendsto (fun a : ℝ => a^(n+1)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun a : ℝ => a^(n+1)) 0 := by fun_prop
        simpa using (hc.continuousWithinAt (s:=Ioi 0)).tendsto
      have hk := (hl z h hS).mul ha
      rw [mul_zero] at hk
      refine tendsto_nhds_unique (along hf h) (hk.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with a ha'
      exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < a from ha').ne')
    have he (p : ℝ × X) (hp : p ∈ Metric.ball ((0:ℝ),y) r) (hn : p.1 ≠ 0) :
        F p / p.1^(n+1) = divide F p / p.1^n := by
      have hh := factor hf hp
      rw [hz p.2 (in_ball hp),sub_zero] at hh
      rw [← hh,pow_succ]
      field_simp
    have hq : Smooth (result (divide F) g n) y r := by
      apply ih (divide_smooth hf)
      intro z h hS
      have hc : Continuous (fun a : ℝ => (a,z)) := by fun_prop
      have ht : Tendsto (fun a : ℝ => (a,z)) (𝓝[>] 0) (𝓝 ((0:ℝ),z)) :=
        hc.continuousWithinAt.tendsto
      apply (hl z h hS).congr'
      filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds (in_slice h)),
        self_mem_nhdsWithin] with a ha ha'
      exact he (a,z) ha (show 0 < a from ha').ne'
    apply congr hq
    intro p hp
    by_cases hn : p.1 = 0
    · simp only [result,ite_eq_left hn]
    · simp only [result,ite_eq_right hn,he p hp hn]

end Division
/-- The trace values need be known only on a dense subset near the
chosen auxiliary parameter. The conclusion is smooth across the slice,
including approach from the other side of the divisor. -/
theorem smooth_divide_parametric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × X → ℝ} {g : X → ℝ} {y : X} {S : Set X}
    (n : ℕ) (hf : ContDiffAt ℝ ⊤ F (0,y)) (hs : Dense S) (hg : Continuous g)
    (hl : ∀ᶠ z in 𝓝 y, z ∈ S → Tendsto (fun a => F (a,z) / a^n) (𝓝[>] 0) (𝓝 (g z))) :
    ContDiffAt ℝ ∞ (fun p : ℝ × X => if p.1 = 0 then g p.2 else F p / p.1^n) (0,y) := by
  have hc : ContinuousAt (fun p : ℝ × X => p.2) (0,y) := continuousAt_snd
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by simp)).and (hc.tendsto.eventually hl))
  have hF : Division.Smooth F y r := fun _ hp => (he hp).1.of_le le_top
  have hq := Division.removable n hF hs hg
    (fun z hz => (he (y:=((0:ℝ),z)) (Division.in_slice hz)).2)
  exact hq (0,y) (Metric.mem_ball_self hr)

/-- Dense tests suffice for first-order implicit differentiation in the
five real coordinates of the host slice. -/
theorem smooth_divide {F : ℝ × Strip.V → ℝ} {g : Strip.V → ℝ} {y : Strip.V}
    {S : Set Strip.V} (n : ℕ) (hf : ContDiffAt ℝ ⊤ F (0,y)) (hs : Dense S)
    (hg : Continuous g)
    (hl : ∀ z ∈ S, Tendsto (fun a => F (a,z) / a^n) (𝓝[>] 0) (𝓝 (g z))) :
    ContDiffAt ℝ 1 (fun p : ℝ × Strip.V => if p.1 = 0 then g p.2 else F p / p.1^n) (0,y) :=
  (smooth_divide_parametric n hf hs hg (Eventually.of_forall hl)).of_le (by simp)

end TriOctagon.ABC
