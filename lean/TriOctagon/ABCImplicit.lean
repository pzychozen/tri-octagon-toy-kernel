module

public import TriOctagon.ABCGlue
public import TriOctagon.D1Border

/-! A jointly real analytic residual gives an analytic continuation
through each selected root, even at seams and at the right endpoint. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip Filter Topology

variable {R : Field} {f : ℝ → V} {μ : ℝ}

theorem nonsingular (hi : Inputs R) (hf : Graph R f) (ht : μ ∈ corridor) :
    ∃ d : M, HasFDerivAt (R μ) (derivative d) (f μ) ∧ Function.Injective (derivative d) := by
  obtain ⟨i,hp,hs⟩ := covered ht
  obtain ⟨hx,_⟩ := hf.2 i hp _ hs
  obtain ⟨d,hd,hv⟩ := (hi i hp).state _ hs _ hx
  exact ⟨d,hd,((pass ⟨i,hp⟩).regular hv).2⟩

theorem extend (hi : Inputs R) (hf : Graph R f) (ht : μ ∈ corridor)
    (ha : ContDiffAt ℝ ⊤ (fun z : ℝ × V => R z.1 z.2) (μ,f μ)) :
    ∃ g : ℝ → V, g μ = f μ ∧ AnalyticAt ℝ g μ ∧ g =ᶠ[𝓝[corridor] μ] f ∧
      ∀ᶠ b in 𝓝 μ, R b (g b) = 0 := by
  let G : Field := fun b x => R b (f μ + x)
  have hg : G μ 0 = 0 := by simpa [G] using (graph_bounds hf ht).1
  have hs : ContDiffAt ℝ ⊤ (D1.pack G) (μ,0) := by
    refine ContDiffAt.prodMk (by fun_prop) ?_
    let c (v : ℝ × V) := (v.1,f μ + v.2)
    have hc : ContDiffAt ℝ ⊤ c (μ,0) := by unfold c; fun_prop
    have ha' : ContDiffAt ℝ ⊤ (fun z : ℝ × V => R z.1 z.2) (c (μ,0)) := by simpa [c] using ha
    exact ha'.comp _ hc
  obtain ⟨d,hd,hj⟩ := nonsingular hi hf ht
  have hb (v : V) (hv : HasDerivAt (fun t : ℝ => G μ (t • v)) 0 0) : v = 0 := by
    have hp := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (f μ)
    have he := hd.comp_hasDerivAt_of_eq 0 hp (by simp)
    apply hj
    rw [map_zero]
    simpa using he.unique hv
  obtain ⟨y,hy,hh,hu,hr⟩ := D1.local_root hg hs (D1.pack_inj hs hb)
  refine ⟨fun b => f μ + y b,by simp [hy],analyticAt_const.add hh,?_,hr⟩
  have hc : Tendsto (fun b => f b - f μ) (𝓝[corridor] μ) (𝓝 0) := by
    simpa using (hf.1 μ ht).tendsto.sub (tendsto_const_nhds (x := f μ))
  have hp : Tendsto (fun b => (b,f b - f μ)) (𝓝[corridor] μ) (𝓝 (μ,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hc
  filter_upwards [hp.eventually hu,self_mem_nhdsWithin] with b hb hs
  have hy' : y b = f b - f μ := hb (by simpa [G] using (graph_bounds hf hs).1)
  simp [hy']

end TriOctagon.ABC
