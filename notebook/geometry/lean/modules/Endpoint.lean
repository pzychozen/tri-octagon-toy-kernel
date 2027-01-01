import TriOctagon.ABCCorridor

/-!
# The terminal value 1/200 lies inside a strip of attracting cycles

Use the same phase-strength interval and the same quotient trap as the
public proof. The exact phase parameter of the selected host leaves
strict slack on the right. All bounds below refer to mathematical real
arithmetic. This is a local theorem about the selected solution.
-/

set_option autoImplicit false
noncomputable section

namespace TriOctagon.Endpoint

open Filter Topology Alternating
open Strip (V reflect)
open StripNewton (Parameters domain update)
open BranchChart (q slice)
open FlipArithmetic (Host val)
open ABC (model)

def stop : ℝ := 1/200

def strength (u : BranchChart.U) := (1 + 1 / val u FlipJet.m₁) / 9

def edge (u : BranchChart.U) := 372476395/10^9 - strength u

def band (u : BranchChart.U) := Set.Icc (4999/10^6 : ℝ) (edge u)

variable {u : BranchChart.U} {μ : ℝ} {z : V}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem phase_bounds (hu : Host u) (fx : FlipJet.Mu u u = u) :
    367476394604213536 / 10^18 < strength u ∧
    strength u < 367476394604213537 / 10^18 := by
  have h := CriticalSeed.critical_parameter hu fx
  change Strip.In (CriticalSeed.critLo, CriticalSeed.critLo+1)
    (strength u * (2:ℝ)^1408) at h
  have h₁ : (CriticalSeed.critLo : ℝ) ≤ strength u * 2^1408 := h.1
  have h₂ : strength u * 2^1408 ≤ ((CriticalSeed.critLo + 1 : ℤ) : ℝ) := h.2
  have eq : (2:ℝ)^1408 = ((2:ℝ)^176)^8 := by rw [← pow_mul]
  rw [eq] at h₁ h₂
  norm_num [CriticalSeed.critLo] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem edge_bounds (hu : Host u) (fx : FlipJet.Mu u u = u) :
    stop + 395786463 / 10^18 < edge u ∧
    edge u < stop + 395786464 / 10^18 := by
  have h := phase_bounds hu fx
  unfold stop edge
  constructor <;> linarith only [h.1,h.2]

theorem includes (hu : Host u) (fx : FlipJet.Mu u u = u) :
    StripPath.I ⊆ band u := by
  intro t ht
  refine ⟨ht.1, ht.2.trans ?_⟩
  have h := (edge_bounds hu fx).1
  unfold stop at h
  linarith only [h]

theorem inside_band (hu : Host u) (fx : FlipJet.Mu u u = u) :
    band u ∈ 𝓝 stop := by
  apply Icc_mem_nhds
  · norm_num [stop]
  · linarith only [(edge_bounds hu fx).1]

theorem params (hu : Host u) (fx : FlipJet.Mu u u = u) (h : μ ∈ band u) :
    Parameters (model u μ) := by
  have p := (CriticalSeed.seed hu fx).params (μ:=stop) (by norm_num [StripCase.window,stop])
  refine ⟨p.u,p.k,?_,p.ε,p.g⟩
  change Boxes.In StripGraph.lam (strength u + μ)
  have hl := h.1
  have hh : μ ≤ 372476395/10^9 - strength u := h.2
  norm_num [StripGraph.lam, StripGraph.billion, Boxes.In, Boxes.S]
  constructor <;> linarith only [hl,hh,(phase_bounds hu fx).1]

def Root (u : BranchChart.U) (t : ℝ) (y : V) : Prop :=
  y ∈ domain ∧ q (model u t) y = reflect y

theorem interior (p : Parameters (model u μ)) (h : Root u μ z) :
    domain ∈ 𝓝 z := by
  have hl := p.lip h.1 StripNewton.center_mem
  rw [(p.fixed_iff _).mpr h.2] at hl
  apply Metric.closedBall_mem_nhds_of_mem
  rw [Metric.mem_ball]
  unfold StripNewton.r₀
  linarith only [hl,p.center_bound,dist_triangle z (update (model u μ) StripNewton.c) StripNewton.c]

/-- Pointwise consequences for the actual native dynamics. -/
theorem native (p : Parameters (model u μ)) (h : Root u μ z) :
    ABC.Alternates (model u μ) (slice u z) ∧
    ABC.Attracting (model u μ) (F (model u μ) (slice u z)) ∧
    StripLift.Stable (model u μ) z := by
  have s := StripLift.stable p h.1 h.2
  have he := s.1
  obtain ⟨hx,hy,hg⟩ := EntranceReadout.signs p h.1
  exact ⟨⟨he, he.primitive.1, he.primitive.2, s.2.2, hx, hy, hg, he.reversal.2.2.2⟩,
         ABC.phase_successor he s.2.2,s⟩

theorem joint_update (p : Parameters (model u μ)) (h : Root u μ z) :
    ContDiffAt ℝ ⊤ (fun y : ℝ × V => update (model u y.1) y.2) (μ,z) := by
  have hs : ContDiffAt ℝ ⊤ Prod.fst (μ,z) := by fun_prop
  have hz : ContDiffAt ℝ ⊤ Prod.snd (μ,z) := by fun_prop
  have he := StripCase.cycle p h.1 h.2
  have hq := ABC.q_smooth hs hz he
  exact hz.sub ((Strip.derivative (Strip.real StripNewton.A)).contDiff.contDiffAt.comp _
    ((reflect.contDiff.contDiffAt.comp _ hq).sub hz))

/-- A preconditioned residual. The verified 1/4 bound on the solver
derivative excludes a kernel of I minus that derivative. -/
theorem local_graph (p : Parameters (model u μ)) (h : Root u μ z) :
    ∃ w : ℝ → V, w μ = z ∧ AnalyticAt ℝ w μ ∧
      ∀ᶠ b in 𝓝 μ, w b ∈ domain ∧ update (model u b) (w b) = w b := by
  let R : ℝ → V → V := fun b x => update (model u b) (z+x) - (z+x)
  have hz : R μ 0 = 0 := by simp [R,(p.fixed_iff _).mpr h.2]
  have ha : ContDiffAt ℝ ⊤ (D1.pack R) (μ,0) := by
    have hc : ContDiffAt ℝ ⊤ (fun v : ℝ × V => (v.1,z+v.2)) (μ,0) := by fun_prop
    have hj : ContDiffAt ℝ ⊤ (fun y : ℝ × V => update (model u y.1) y.2) (μ,z+0) := by
      simpa using joint_update p h
    exact ContDiffAt.prodMk (by fun_prop) ((hj.comp (μ,0) (f:=fun v : ℝ × V => (v.1,z+v.2)) hc).sub hc.snd)
  have hb (v : V) (hv : HasDerivAt (fun t : ℝ => R μ (t • v)) 0 0) : v = 0 := by
    obtain ⟨hd,hn⟩ := p.update_bound z h.1
    have hp := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
    have ht := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)).sub hp
    have he : fderiv ℝ (update (model u μ)) z v = v :=
      by simpa using (sub_eq_zero.mp (ht.unique hv))
    have hl := (fderiv ℝ (update (model u μ)) z).le_opNorm v
    rw [he] at hl
    exact norm_le_zero_iff.mp (by nlinarith only [hl,hn,norm_nonneg v])
  obtain ⟨v,hv,hva,_,hr⟩ := D1.local_root hz ha (D1.pack_inj ha hb)
  have hc : Tendsto (fun b => z + v b) (𝓝 μ) (𝓝 z) := by
    simpa only [hv,add_zero] using
      (tendsto_const_nhds (x:=z)).add hva.continuousAt.tendsto
  refine ⟨fun b => z + v b,by simp [hv],analyticAt_const.add hva,?_⟩
  filter_upwards [hc (interior p h),hr] with b hb h₁ using ⟨hb,sub_eq_zero.mp h₁⟩

def Along (u : BranchChart.U) (w : ℝ → V) : Prop :=
  ∀ t ∈ band u, Root u t (w t)

theorem choose_graph (hu : Host u) (fx : FlipJet.Mu u u = u) : ∃ w, Along u w := by
  classical
  have h (t : ℝ) : ∃ x, t ∈ band u → Root u t x := by
    by_cases ht : t ∈ band u
    · obtain ⟨x,hx,_⟩ := (params hu fx ht).existsUnique
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  exact Classical.axiomOfChoice h

variable {w : ℝ → V}

theorem analytic_along (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hw : Along u w) (h : μ ∈ band u) :
    ∃ r : ℝ → V, AnalyticAt ℝ r μ ∧ r =ᶠ[𝓝[band u] μ] w := by
  obtain ⟨r,_,ha,hr⟩ := local_graph (params hu fx h) (hw _ h)
  refine ⟨r,ha,?_⟩
  filter_upwards [hr.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hm
  have p := params hu fx hm
  exact p.unique ht.1 (hw _ hm).1 ((p.fixed_iff _).mp ht.2) (hw _ hm).2

theorem analytic_at_stop (hu : Host u) (fx : FlipJet.Mu u u = u) (hw : Along u w) :
    AnalyticAt ℝ w stop := by
  obtain ⟨r,ha,he⟩ := analytic_along hu fx hw (mem_of_mem_nhds (inside_band hu fx))
  rw [nhdsWithin_eq_nhds.mpr (inside_band hu fx)] at he
  exact ha.congr he

variable {f : ℝ → V}

/-- Agreement with the graph reached by the Fourier trajectory at stop.
The identification covers the original strip, not only one point. -/
theorem overlap (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hj : ABC.Joined u f) (hw : Along u w) : Set.EqOn w f StripPath.I := by
  have hm : StripPath.I ⊆ ABC.positive :=
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1,h.2⟩
  intro b hb
  have hf := StripPath.connected (CriticalSeed.seed hu fx)
    (hj.continuous.mono (fun _ h => ABC.included (hm h)))
    (fun t h => (hj.exchange t (hm h)).1)
    (fun _ h => hj.identity _ (CaptureSlope.Closed.of_up h)) hb
  have hi := includes hu fx hb
  exact (params hu fx hi).unique (hw _ hi).1 hf.1 (hw _ hi).2 (hj.exchange _ (hm hb)).1

def glued (f w : ℝ → V) (t : ℝ) := if t ≤ stop then f t else w t

theorem old_side (f w : ℝ → V) : Set.EqOn (glued f w) f ABC.corridor := by
  intro t ht
  exact ite_eq_left ht.2

theorem new_side (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hj : ABC.Joined u f) (hw : Along u w) :
    Set.EqOn (glued f w) w (band u) := by
  intro t ht
  unfold glued
  split
  · next h => exact (overlap hu fx hj hw (show t ∈ StripPath.I from ⟨ht.1,h⟩)).symm
  · rfl

theorem analytic_glued (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hj : ABC.Joined u f) (hw : Along u w) (h : μ ∈ Set.Ioo (0:ℝ) (edge u)) :
    AnalyticAt ℝ (glued f w) μ := by
  by_cases hμ : μ < stop
  · obtain ⟨r,_,ha,he,_⟩ := hj.extension _ ⟨h.1,hμ.le⟩
    have hn : ABC.corridor ∈ 𝓝 μ := Icc_mem_nhds h.1 hμ
    rw [nhdsWithin_eq_nhds.mpr hn] at he
    exact ha.congr (he.trans (by
      filter_upwards [hn] with t ht using (old_side f w ht).symm))
  · have hn : band u ∈ 𝓝 μ := Icc_mem_nhds
      (lt_of_lt_of_le (by norm_num [stop]) (le_of_not_gt hμ)) h.2
    obtain ⟨r,ha,he⟩ := analytic_along hu fx hw (mem_of_mem_nhds hn)
    rw [nhdsWithin_eq_nhds.mpr hn] at he
    exact ha.congr (he.trans (by
      filter_upwards [hn] with t ht using (new_side hu fx hj hw ht).symm))

def NativeStable (u : BranchChart.U) (t : ℝ) (z : V) : Prop :=
  let p := model u t
  let x := slice u z
  Exchanged p x ∧ F p (F p x) = x ∧ F p x ≠ x ∧
    ABC.Attracting p x ∧ ABC.Attracting p (F p x)

def extended : ℝ := stop + 395786463 / 10^18

theorem extended_lt (hu : Host u) (fx : FlipJet.Mu u u = u) :
    extended < edge u := (edge_bounds hu fx).1

theorem whole_branch {g : ℝ → V} (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hg : ABC.StableFamily u g) (hw : Along u w)
    (h : μ ∈ Set.Ioc (0:ℝ) (edge u)) :
    NativeStable u μ (glued (ABC.branch u g) w μ) := by
  by_cases hμ : μ ≤ stop
  · have h₀ : μ ∈ ABC.positive := ⟨h.1,hμ⟩
    rw [old_side _ _ (ABC.included h₀)]
    have he := hg.2.1.regular _ h₀
    have hs := hg.2.2 _ h₀
    exact ⟨he,he.primitive.1,he.primitive.2,hs.2⟩
  · have ht : μ ∈ band u :=
      ⟨le_trans (by norm_num [stop]) (le_of_not_ge hμ),h.2⟩
    rw [new_side hu fx hg.2.1 hw ht]
    obtain ⟨ha,hb,_⟩ := native (params hu fx ht) (hw _ ht)
    exact ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,hb⟩

/-- The selected family extends to a larger closed parameter range with
a single analytic quotient graph at all positive interior points. -/
theorem continuation :
    ∃ u : BranchChart.U, Host u ∧ FlipJet.Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧ extended < edge u ∧
        (∀ t ∈ Set.Ioo (0:ℝ) (edge u), AnalyticAt ℝ y t) ∧
        (∀ t ∈ Set.Ioc (0:ℝ) (edge u), NativeStable u t (y t)) ∧
        ∀ t ∈ band u, Root u t (y t) ∧
          (∀ v, Root u t v → v = y t) ∧
          ABC.Alternates (model u t) (slice u (y t)) ∧
          StripLift.Stable (model u t) (y t) := by
  obtain ⟨u,⟨hu,fx,g,hg,_⟩,_⟩ := ABC.attracting_corridor
  obtain ⟨w,hw⟩ := choose_graph hu fx
  refine ⟨u,hu,fx,g,glued (ABC.branch u g) w,hg,old_side _ _,
    extended_lt hu fx,fun _ => analytic_glued hu fx hg.2.1 hw,
    fun _ => whole_branch hu fx hg hw,?_⟩
  intro t ht
  rw [new_side hu fx hg.2.1 hw ht]
  have hp := params hu fx ht
  have h := hw t ht
  have ha := native hp h
  exact ⟨h,fun _ hv => hp.unique hv.1 h.1 hv.2 h.2,ha.1,ha.2.2⟩

def radius : ℝ := 395786463 / 10^18

theorem symmetric (hu : Host u) (fx : FlipJet.Mu u u = u)
    (h : |μ - stop| ≤ radius) :
    μ ∈ band u ∧ μ ∈ Set.Ioo (0:ℝ) (edge u) := by
  have ha := abs_le.mp h
  have hl : 4999/10^6 ≤ μ := by
    unfold radius stop at ha
    linarith only [ha.1]
  have hh : μ < edge u := by
    have he := extended_lt hu fx
    unfold extended at he
    unfold radius at ha
    linarith only [he,ha.2]
  exact ⟨⟨hl,hh.le⟩,lt_of_lt_of_le (by norm_num) hl,hh⟩

/-- The two native members, including the live nonlinear update, extend
real analytically with the phase parameter. -/
theorem native_analytic (ha : AnalyticAt ℝ f μ) (hs : NativeStable u μ (f μ)) :
    AnalyticAt ℝ (fun b => slice u (f b)) μ ∧
    AnalyticAt ℝ (fun b => F (model u b) (slice u (f b))) μ := by
  have hc : ContDiffAt ℝ ⊤ (fun b => slice u (f b)) μ :=
    (ABC.smooth_slice u).contDiffAt.comp μ ha.contDiffAt
  have hd : ContDiffAt ℝ ⊤ (fun b => F (model u b) (slice u (f b))) μ :=
    contDiffAt_pi.mpr fun i => ABC.F_smooth contDiffAt_id hc hs.1.live i
  exact ⟨hc.analyticAt,hd.analyticAt⟩

def Persists (u : BranchChart.U) (f : ℝ → V) (b : ℝ) : Prop :=
  NativeStable u b (f b) ∧ ABC.Alternates (model u b) (slice u (f b)) ∧
  StripLift.Stable (model u b) (f b) ∧
  AnalyticAt ℝ (fun t => slice u (f t)) b ∧
  AnalyticAt ℝ (fun t => F (model u t) (slice u (f t))) b

/-- The original Fourier limit point is interior with respect to these
properties. No launch from another parameter is asserted here. -/
theorem not_a_boundary :
    ∃ u : BranchChart.U, Host u ∧ FlipJet.Mu u u = u ∧
      ∃ (g y : ℝ → V), ABC.StableFamily u g ∧
        Set.EqOn y (ABC.branch u g) ABC.corridor ∧
        ABC.Receives u y ∧
        (∀ t, |t-stop| ≤ radius → Persists u y t) ∧
        ∀ δ : ℝ, 0 < δ → ∃ t, stop < t ∧ t < stop + δ ∧ Persists u y t := by
  obtain ⟨u,hu,fx,g,y,hg,he,_,ha,hs,ht⟩ := continuation
  have hp (t : ℝ) (h : |t-stop| ≤ radius) : Persists u y t := by
    obtain ⟨hi,hj⟩ := symmetric hu fx h
    have hst := hs t ⟨hj.1,hj.2.le⟩
    exact ⟨hst,(ht t hi).2.2.1,(ht t hi).2.2.2,native_analytic (ha t hj) hst⟩
  refine ⟨u,hu,fx,g,y,hg,he,?_,hp,?_⟩
  · have heq := he (show (1:ℝ)/200 ∈ ABC.corridor by norm_num [ABC.corridor])
    unfold ABC.Receives
    rw [heq]
    exact hg.2.1.arrival
  · intro δ hδ
    let d := min radius (δ/2)
    have hd : 0 < d := lt_min (by norm_num [radius]) (by positivity)
    refine ⟨stop+d, lt_add_of_pos_right _ hd, add_lt_add_right ?_ _, hp _ ?_⟩
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ])
    · rw [add_sub_cancel_left,abs_of_pos hd]
      exact min_le_left _ _

#print axioms TriOctagon.Endpoint.continuation
#print axioms TriOctagon.Endpoint.not_a_boundary

end TriOctagon.Endpoint
