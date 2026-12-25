module

public import TriOctagon.TwistBalance
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue

/-! RD §3, compact-parameter continuation. The preconditioned residual and
its differentiability in the unknowns are explicit hypotheses. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ResponseDrift
open Filter Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem root_ball {ρ : ℝ} (hρ : 0 < ρ) (f : E → E)
    (h : ∀ u, ‖u‖ ≤ ρ → DifferentiableAt ℝ f u ∧ ‖fderiv ℝ f u‖ < 1/2)
    (h₀ : ‖f 0‖ < ρ/2) : ∃! u, ‖u‖ ≤ ρ ∧ f u = u := by
  let B := closedBall (0:E) ρ
  have mem (u : E) : u ∈ B ↔ ‖u‖ ≤ ρ := by simp [B]
  have hi : (0:E) ∈ B := (mem _).mpr (by simp [hρ.le])
  have hdist (a b : E) (ha : a ∈ B) (hb : b ∈ B) :
      ‖f a - f b‖ ≤ (1/2) * ‖a - b‖ :=
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => (h u ((mem u).mp hu)).1)
      (fun u hu => (h u ((mem u).mp hu)).2.le) hb ha
  have maps : Set.MapsTo f B B := by
    intro a ha
    have he := hdist a 0 ha hi
    rw [sub_zero] at he
    exact (mem _).mpr (by linarith [norm_sub_norm_le (f a) (f 0),(mem a).mp ha])
  let q : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hc : ContractingWith q (maps.restrict f _ _) := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro a b
    change dist (f a) (f b) ≤ (1/2:ℝ)*dist (a:E) (b:E)
    simpa only [dist_eq_norm] using hdist _ _ a.property b.property
  obtain ⟨a,ha,hfa,_⟩ := hc.exists_fixedPoint' (isClosed_closedBall.isComplete)
    maps hi (edist_ne_top _ _)
  change f a = a at hfa
  refine ⟨a,⟨(mem a).mp ha,hfa⟩,?_⟩
  rintro b ⟨hb,hfb⟩
  have he := hdist b a ((mem b).mpr hb) ha
  rw [hfb,hfa] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

/-- The pointwise hypotheses are local in all three variables. In the paper
G(h,x,y) = y − A(h)⁻¹ R(h,y,x). A good point has a regular state and prestage,
and solving the fixed-point equation there solves the intended residual. -/
structure LocalData (G : ℝ → P → E → E) (good : ℝ → P → E → Prop) : Prop where
  ref : ∀ h ∈ rangeH, G h 0 0 = 0
  cont : ∀ h ∈ rangeH, ContinuousAt (fun z : P × ℝ => G z.2 z.1 0) (0,h)
  zero : ∀ h ∈ rangeH, fderiv ℝ (G h 0) 0 = 0
  jac : ∀ h ∈ rangeH, ContinuousAt
    (fun z : (P × E) × ℝ => fderiv ℝ (G z.2 z.1.1) z.1.2) ((0,0),h)
  region : ∀ h ∈ rangeH, ∀ᶠ z : (P × E) × ℝ in 𝓝 ((0,0),h),
    DifferentiableAt ℝ (G z.2 z.1.1) z.1.2 ∧ good z.2 z.1.1 z.1.2

theorem common_radius {G : ℝ → P → E → E} {good : ℝ → P → E → Prop} (hd : LocalData G good) :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ∀ x : P, ‖x‖ < δ → ∀ h ∈ rangeH,
      ∃! u : E, ‖u‖ ≤ ρ ∧ G h x u = u ∧ good h x u := by
  have hi : IsCompact rangeH := isCompact_Icc
  have hu : ∀ᶠ z : P × E in 𝓝 (0,0), ∀ h ∈ rangeH,
      (DifferentiableAt ℝ (G h z.1) z.2 ∧ good h z.1 z.2) ∧
      ‖fderiv ℝ (G h z.1) z.2‖ < 1/2 := by
    apply hi.eventually_forall_of_forall_eventually
    intro h hh
    exact (hd.region h hh).and ((hd.jac h hh).norm.eventually_lt continuousAt_const
      (show ‖fderiv ℝ (G h 0) 0‖ < 1/2 by rw [hd.zero h hh]; norm_num))
  obtain ⟨a,ha,hU⟩ := Metric.mem_nhds_iff.mp hu
  let ρ := a/2
  have hρ : 0 < ρ := by unfold ρ; linarith
  have hv : ∀ᶠ x : P in 𝓝 0, ∀ h ∈ rangeH, ‖G h x 0‖ < ρ/2 := by
    apply hi.eventually_forall_of_forall_eventually
    intro h hh
    exact (hd.cont h hh).norm.eventually_lt continuousAt_const
      (show ‖G h 0 0‖ < ρ/2 by rw [hd.ref h hh,norm_zero]; positivity)
  obtain ⟨b,hb,hV⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨min a b,ρ,lt_min ha hb,hρ,?_⟩
  intro x hx h hh
  have hz (u : E) (hu : ‖u‖ ≤ ρ) : (x,u) ∈ ball ((0:P),(0:E)) a := by
    rw [mem_ball,Prod.dist_eq,dist_zero_right,dist_zero_right]
    exact max_lt (lt_min_iff.mp hx).1 (by unfold ρ at hu; linarith)
  have hm (u : E) (hu : ‖u‖ ≤ ρ) := hU (hz u hu) h hh
  obtain ⟨u,⟨h₁,h₂⟩,hun⟩ := root_ball hρ (G h x)
    (fun v hv => ⟨(hm v hv).1.1,(hm v hv).2⟩)
    (hV (show x ∈ ball 0 b by rw [mem_ball,dist_zero_right]; exact (lt_min_iff.mp hx).2) h hh)
  exact ⟨u,⟨h₁,h₂,(hm u h₁).1.2⟩,fun v hv => hun v ⟨hv.1,hv.2.1⟩⟩

/-- The linearized aligned equation on the mean-zero coefficient plane. -/
theorem aligned_tangent (x v : Vec) (hx : centered x)
    (he : ∀ i, -2*v i + (sigma v-3*v i)/6 + x i = 0) :
    v = (2/5:ℝ) • x := by
  have hv : sigma v = 0 := by
    unfold centered at hx
    rw [NormalForms.sum3] at hx
    simp only [sigma,NormalForms.sum3] at he ⊢
    linarith [he 0,he 1,he 2]
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  linarith [he i]

theorem aligned_le {r s x : Vec} (hr : aligned x r) (hs : aligned x s) : r ≤ s := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => r i / s i)
    Finset.univ_nonempty
  have hj (j : Site) : r j * s i ≤ r i * s j :=
    (div_le_div_iff₀ (hs j).1 (hs i).1).mp (hi j (Finset.mem_univ j))
  have hsum : sigma r * s i ≤ r i * sigma s := by
    rw [sigma,sigma,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hj j
  have ha : r i ≤ s i := by
    by_contra! hgt
    have hm := mul_pos (mul_pos (hr i).1 (hs i).1)
      (show 0 < r i^2 - s i^2 by nlinarith [(hs i).1])
    have hf := congrArg (fun t => t*s i) (hr i).2
    have hg := congrArg (fun t => t*r i) (hs i).2
    linarith only [hf,hg,hsum,hm]
  exact fun j => le_of_mul_le_mul_right
    ((hj j).trans ((mul_le_mul_of_nonneg_right ha (hs j).1.le).trans_eq (mul_comm _ _))) (hs i).1

/-- This comparison needs no assumed uniqueness of implicit germs. -/
theorem aligned_unique {r s x : Vec} (hr : aligned x r) (hs : aligned x s) : r = s :=
  le_antisymm (aligned_le hr hs) (aligned_le hs hr)

end TriOctagon.ResponseDrift
