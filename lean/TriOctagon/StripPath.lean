module

public import TriOctagon.StripEndpoint

/-! The terminal family is continuous. Any continuous exchanged family ending
at the M3 point must follow it throughout this strip, by exclusion of boundary zeros. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StripPath
open Strip StripGraph StripNewton StripCase StripEndpoint Alternating Metric Filter Topology
open scoped ComplexConjugate

def I := Set.Icc (4999/10^6 : ℝ) (1/200)
variable {u : BranchChart.U} {m μ : ℝ} {z : V}

theorem inside (h : Seed u m) (hμ : μ ∈ I) (hz : z ∈ domain)
    (he : BranchChart.q (paper u m μ) z = reflect z) : dist z c < r₀ := by
  have hp := h.params hμ
  have hl := hp.lip hz center_mem
  rw [(hp.fixed_iff _).mpr he] at hl
  unfold r₀
  linarith only [hl,hp.center_bound,dist_triangle z (update (paper u m μ) c) c]

theorem no_exit (h : Seed u m) {f : ℝ → V} (hf : ContinuousOn f I)
    (hr : ∀ t ∈ I, BranchChart.q (paper u m t) (f t) = reflect (f t))
    (hend : f (1/200) ∈ domain) (hμ : μ ∈ I) : f μ ∈ domain := by
  by_contra hn
  have hm : 1/200 ∈ I := by norm_num [I]
  have hg : ContinuousOn (fun t => dist (f t) c) (Set.Icc μ (1/200)) :=
    (continuous_dist.comp_continuousOn (hf.prodMk (continuousOn_const (c:=c)))).mono
      (Set.Icc_subset_Icc hμ.1 le_rfl)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hμ.2 hg
    (show r₀ ∈ Set.Icc _ _ from ⟨(inside h hm hend (hr _ hm)).le,
      le_of_not_ge (show ¬dist (f μ) c ≤ r₀ from hn)⟩)
  have hi : t ∈ I := ⟨hμ.1.trans ht.1,ht.2⟩
  exact (inside h hi (show f t ∈ domain from he.le) (hr t hi)).ne he

theorem connected (h : Seed u m) {f : ℝ → V} (hf : ContinuousOn f I)
    (hr : ∀ t ∈ I, BranchChart.q (paper u m t) (f t) = reflect (f t))
    (hu : ∀ y, Up y → BranchChart.q (paper u m (1/200))
      (BranchChart.q (paper u m (1/200)) y) = y → y = f (1/200))
    (hμ : μ ∈ I) :
    f μ ∈ domain ∧ (∃ d : M, HasFDerivAt
      (BranchChart.q (paper u m μ) ∘ BranchChart.q (paper u m μ)) (J d) (f μ) ∧
      ‖changed d‖ < 9601/10000) ∧
    ∀ᶠ y in 𝓝 (f μ), Tendsto
      (fun n : ℕ => (BranchChart.q (paper u m μ) ∘ BranchChart.q (paper u m μ))^[n] y)
        atTop (𝓝 (f μ)) := by
  have hm := no_exit h hf hr (endpoint_identification h hu).1 hμ
  have hp := h.params hμ
  exact ⟨hm,StripCase.derivative hp hm (hr _ hμ),(hp.fullInput hm).attraction (hr _ hμ)⟩

theorem varies (h : Seed u m) (hμ : μ ∈ I) (hz : z ∈ domain) :
    ContinuousAt (fun t => update (paper u m t) z) μ := by
  let P := fun t => paper u m t
  have ht (i : Site) : Continuous (fun t => turned (P t) z i) := by
    simp only [turned,F,Native.step,Native.sync,Native.turn,Native.kick,input,P,paper]
    fun_prop
  have ha : Continuous (fun t => anc (P t) z) := by
    change Continuous (fun t => ∑ i, (u i : ℂ) * turned (P t) z i)
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (ht i)
  have hn := denom_ne (h.params hμ) hz
  have hg (i : Site) : ContinuousAt (fun t => out (P t) z i) μ := by
    change ContinuousAt (fun t => conj (anc (P t) z / (‖anc (P t) z‖:ℂ)) * turned (P t) z i) μ
    apply ContinuousAt.mul _ (ht i).continuousAt
    refine Complex.continuous_conj.continuousAt.comp
      (ha.continuousAt.div (Complex.continuous_ofReal.comp ha.norm).continuousAt ?_)
    simpa [P] using hn
  have hq : ContinuousAt (fun t => BranchChart.q (P t) z) μ := by
    apply continuousAt_pi.mpr
    intro i
    change ContinuousAt (fun t => BranchChart.proj u (out (P t) z) i) μ
    fin_cases i <;> norm_num [BranchChart.proj,BranchChart.dot] <;> fun_prop (disch := apply hg)
  exact continuousAt_const.sub ((Strip.derivative (real A)).continuous.continuousAt.comp
    ((reflect.continuous.continuousAt.comp hq).sub continuousAt_const))

theorem graph (h : Seed u m) :
    ∃ f : ℝ → V, ContinuousOn f I ∧ Up (f (1/200)) ∧
      ∀ t ∈ I, f t ∈ domain ∧ BranchChart.q (paper u m t) (f t) = reflect (f t) := by
  classical
  have hex (t : ℝ) : ∃ x, t ∈ I → x ∈ domain ∧ BranchChart.q (paper u m t) x = reflect x := by
    by_cases ht : t ∈ I
    · obtain ⟨x,hx,_⟩ := (h.params ht).existsUnique
      exact ⟨x,fun _ => hx⟩
    · exact ⟨c,fun hm => (ht hm).elim⟩
  choose f hf using hex
  have hm : 1/200 ∈ I := by norm_num [I]
  refine ⟨f,?_,endpoint_inside h (hf _ hm).1 (hf _ hm).2,hf⟩
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (varies h ht (hf _ ht).1)
    (ε/2) (by positivity)
  refine ⟨δ,hδ,fun s hs hst => ?_⟩
  have hl := (h.params hs).lip (hf _ hs).1 (hf _ ht).1
  rw [((h.params hs).fixed_iff _).mpr (hf _ hs).2] at hl
  have hh := hd hst
  rw [((h.params ht).fixed_iff _).mpr (hf _ ht).2] at hh
  linarith only [hl,hh,hε,dist_triangle (f s) (update (paper u m s) (f t)) (f t)]

end TriOctagon.StripPath
