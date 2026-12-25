module

public import TriOctagon.ABCAnalytic
public import TriOctagon.ABCOnset
public import TriOctagon.ABCEnd

/-! ABC-01, conditional only on the primitive enclosures in Inputs.
The selected positive parity has the full normalized M2 limit and
lands in the repaired M3 trap. Uniqueness is restricted to the tested
boxes, or to a germ with the same normalized asymptote. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open BranchChart (q)

variable {u : U} {f : ℝ → V} {μ : ℝ} {i : ℕ} {z : V}

theorem selected (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f)
    (hp : i < 128) (ht : μ ∈ BranchPatches.interval i) (hm : 0 < μ)
    (hz : inverse u μ z ∈ domain (record i)) (he : q (model u μ) z = reflect z)
    (ha : 0 < projection u z) : z = branch u f μ := by
  have hw := chart_inverse hu hm ha
  have hn : 0 < ν (inverse u μ z) := by rw [inverse_nu]; exact div_pos hm (pow_pos ha _)
  have hr : residual u μ (inverse u μ z) = 0 := by rw [equivalent hm hn,hw,he]
  obtain ⟨hx,hv⟩ := hf.2 i hp μ ht
  rw [branch,unique (pass ⟨i,hp⟩) (hi i hp) ht hx hz hv hr,hw]

theorem normalized_limit (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    Tendsto (fun b => inverse u b (branch u f b)) (𝓝[>] 0) (𝓝 (m2 u)) := by
  have hs := (hf.1 0 (by norm_num [corridor])).tendsto.mono_left from_right
  rw [anchored hu hi hf] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,from_right self_mem_nhdsWithin] with b hb ht
  exact (inverse_chart hu (show 0 < b from hb) (nu_pos hf ht)).symm

/-- Alternate identification if only the local uniqueness of M2 is
available. The neighborhood may be arbitrarily small. -/
theorem identify_local (hu : Host u) (hf : Graph (residual u) f) {g : ℝ → V}
    {s : Set (ℝ × V)} (hs : s ∈ 𝓝 (0,0))
    (hl : ∀ b z, (b,z) ∈ s → 0 < b → q (model u b) z = reflect z →
      0 < projection u z → z = g b) : branch u f =ᶠ[𝓝[>] 0] g := by
  have hh := ((continuous hf u) 0 (by norm_num [corridor])).tendsto.mono_left from_right
  rw [collapsed] at hh
  have ht : Tendsto (fun b => (b,branch u f b)) (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hh
  filter_upwards [ht hs,self_mem_nhdsWithin,from_right self_mem_nhdsWithin] with b hb hp hv
  have he := ABC.oriented hu hf (μ:=b) ⟨hp,hv.2⟩
  exact hl _ _ hb hp he.1 he.2

structure Connection (u : U) (z : ℝ → V) : Prop where
  continuous : ContinuousOn z corridor
  zero : z 0 = 0
  smooth : ContDiffOn ℝ ⊤ z positive
  exchange : ∀ b ∈ positive, q (model u b) (z b) = reflect (z b) ∧ 0 < projection u (z b)
  regular : ∀ b ∈ positive, Alternating.Exchanged (model u b) (BranchChart.slice u (z b))
  onset : Tendsto (fun b => inverse u b (z b)) (𝓝[>] 0) (𝓝 (m2 u))
  amplitude : Tendsto (fun b => projection u (z b)^2/b) (𝓝[>] 0) (𝓝 (slope u / val u FlipJet.c))
  germ : ∀ g : ℝ → V, (∀ᶠ b in 𝓝[>] (0:ℝ),
      q (model u b) (g b) = reflect (g b) ∧ 0 < projection u (g b)) →
      Tendsto (fun b => inverse u b (g b)) (𝓝[>] 0) (𝓝 (m2 u)) → z =ᶠ[𝓝[>] 0] g
  endpoint : StripEndpoint.Up (z (1/200))
  identity : ∀ y, CaptureSlope.Closed y → q (model u (1/200)) (q (model u (1/200)) y) = y →
      y = z (1/200)

theorem connection (hu : Host u) (fx : FlipJet.Mu u u = u) (hi : Inputs (residual u)) :
    ∃ g : ℝ → V, Graph (residual u) g ∧ Connection u (branch u g) := by
  obtain ⟨g,hg⟩ := graph hi
  obtain ⟨he,hw⟩ := repaired hu fx hi hg
  exact ⟨g,hg,continuous hg u,collapsed u g,smooth hu hi hg,fun _ ht => ABC.oriented hu hg ht,
    fun _ ht => exchanged hu hg ht,normalized_limit hu hi hg,leading hu hi hg,
    fun _ => identify_normalized hu hi hg,he,hw⟩

theorem pinned : ∃! u : U, Host u ∧ FlipJet.Mu u u = u ∧
    (Inputs (residual u) → ∃ g, Graph (residual u) g ∧ Connection u (branch u g)) := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := FlipJet.unique_host
  have hm := (FlipJet.host_model x).trans fx
  refine ⟨x,⟨hx,hm,connection hx hm⟩,?_⟩
  rintro y ⟨hy,fy,_⟩
  exact hu y ⟨hy,(FlipJet.host_model y).symm.trans fy⟩

end TriOctagon.ABC
