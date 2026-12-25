module

public import TriOctagon.ABCGerm

/-! Verify the exact slaved M2 root of the onset equation. Continuity
from the first patch, when supplied, identifies this value as the limit
of the ordinary native residual and gives the amplitude law. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V)

variable {u : U} {f : ℝ → V}

theorem m2_coord (u : U) (i : I) : unscale (m2 u) i = val u (jet i) :=
  div_mul_cancel₀ _ (units_pos i).ne'

theorem half_identity (u : U) : realPart (m2 u) = half u := by
  funext i
  rw [realPart,m2_coord]
  have h₁ : (2:Site) ≠ 0 := by decide
  have h₂ : (2:Site) ≠ 1 := by decide
  rcases (by decide : ∀ k : Site, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
    norm_num [StripGraph.coord,h₁,h₂,jet,half,val_div] <;> rw [val_nat] <;> norm_num

theorem real_zero (hu : Host u) (i : Site) : radial u (m2 u) i = 0 := by
  have hs := FlipJet.slaving hu i
  rw [radial,half_identity]
  unfold FlipJet.radialMap FlipJet.sumR at hs ⊢
  unfold half
  linear_combination -hs/2

theorem m2_source (u : U) (b : Bool) : source u (m2 u) b = val u (cubicCoord b) := by
  simp [source,half_identity]

theorem gains (hu : Host u) : 0 < slope u ∧ 0 < gap u := by
  obtain ⟨h₂,h₁,_⟩ := FlipJet.order hu
  exact ⟨mul_pos (by norm_num) (h₂.trans h₁),sub_pos.mpr ((div_lt_one (h₂.trans h₁)).mpr h₁)⟩

theorem solved (hu : Host u) : limiting u (m2 u) = 0 := by
  have hy : gap u * unscale (m2 u) 3 =
      val u FlipJet.q₂ * val u (cubicCoord false) - val u FlipJet.q₁ * val u (cubicCoord true) := by
    rw [m2_coord]
    change gap u * val u onsetY = _
    rw [onsetY,val_div,val_sub,val_sub,val_one,val_div,val_mul,val_mul]
    exact mul_div_cancel₀ _ (gains hu).2.ne'
  have hn : slope u * unscale (m2 u) 4 = val u FlipJet.c := by
    change slope u * ν (m2 u) = _
    rw [jet_scale]
    exact mul_div_cancel₀ _ (gains hu).1.ne'
  have he := (FlipJet.eigensystem hu).1
  funext i
  fin_cases i
  · exact real_zero hu 0
  · exact real_zero hu 1
  · exact real_zero hu 2
  · norm_num [limiting,m2_source,hy,hn,← projection_cubic u]
    linear_combination -val u (cubicCoord false) * he
  · norm_num [limiting,m2_source,hy,hn,← projection_cubic u]
    linear_combination -val u (cubicCoord true) * he

theorem anchored (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    f 0 = m2 u := anchor hu hi hf (by simpa [residual] using solved hu)

theorem from_right : 𝓝[>] (0:ℝ) ≤ 𝓝[corridor] 0 := by
  apply le_inf nhdsWithin_le_nhds
  apply le_principal_iff.mpr
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/200)).filter_mono
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with b hb he using ⟨(show 0 < b from hb).le,he.le⟩

theorem removable (hi : Inputs (residual u)) {x : V} (hx : x ∈ domain (record 0))
    (hz : residual u 0 x = 0) :
    Tendsto (fun b => ordinary u b x) (𝓝[>] 0) (𝓝 (limiting u x)) := by
  have hm : (0:ℝ) ∈ BranchPatches.interval 0 := by norm_num [BranchPatches.interval,BranchPatches.node]
  have hr : 𝓝[>] (0:ℝ) ≤ 𝓝[BranchPatches.interval 0] 0 := by
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/25600)).filter_mono
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with b hb he
    norm_num [BranchPatches.interval,BranchPatches.node]
    exact ⟨(show 0 < b from hb).le,he.le⟩
  have hs := ((hi 0 (by decide)).atRoot _ hm _ hx hz).tendsto.mono_left hr
  rw [show residual u 0 x = limiting u x by simp [residual]] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  simp [residual,(show 0 < b from hb).ne']

theorem leading (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f) :
    Tendsto (fun b => projection u (branch u f b)^2/b) (𝓝[>] 0)
      (𝓝 (slope u / val u FlipJet.c)) := by
  have hx : ContinuousWithinAt (fun b => ν (f b)) corridor (0:ℝ) :=
    ((continuous_apply 4).continuousAt.comp_continuousWithinAt
      (hf.1 0 (by norm_num [corridor]))).mul continuousWithinAt_const
  have hs := (hx.tendsto.mono_left from_right).inv₀
    (nu_pos hf (by norm_num [corridor] : (0:ℝ) ∈ corridor)).ne'
  rw [show ν (f 0) = val u FlipJet.c / slope u by rw [anchored hu hi hf,jet_scale]; rfl,
    inv_div] at hs
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin,from_right self_mem_nhdsWithin] with b hb ht
  have hn := nu_pos hf ht
  have hp : 0 < b := hb
  rw [branch,projection_chart hu,t,Real.sq_sqrt (div_pos hp hn).le]
  field_simp

end TriOctagon.ABC
