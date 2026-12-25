module

public import TriOctagon.ABCTerminal

/-! The exact normalized M2 leading coefficients from the slaved
Taylor jet lie strictly inside the first patch. This fixes the sign
and scale convention, including the noncritical imaginary component. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V reflect)
open BranchChart (q)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem jet_test : ∀ i : I, (eval (jet i)).ok = true ∧
    Fits (4*(record 0).c i) i (Boxes.times (Boxes.int 4) (eval (jet i)).v) := by decide +kernel

variable {u : U} {f : ℝ → V}

theorem projection_cubic (u : U) :
    val u FlipJet.q₁ * val u (cubicCoord false) + val u FlipJet.q₂ * val u (cubicCoord true)
      = val u FlipJet.c := by
  simp only [cubicCoord,FlipJet.basisE,Bool.false_eq_true,↓reduceIte,FlipJet.c,
    FlipJet.projected,FlipJet.η,FlipJet.dot,FlipJet.sum,cubicVector,val_mul,val_add]
  ring

theorem jet_scale (u : U) :
    ν (m2 u) = val u FlipJet.c / (9 * val u FlipJet.m₁) := by
  have hs : ν (m2 u) = val u onsetNu := div_mul_cancel₀ _ (units_pos 4).ne'
  rw [hs,onsetNu,val_div,val_mul,val_nat]
  norm_num

theorem jet_distance (hu : Host u) : dist (m2 u) (center (record 0)) ≤ 1/4 := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  have hd := contains (jet_test i).2 ((Boxes.exactInt 4).mul (sound hu _ (jet_test i).1))
  rw [m2,center,abs_le]
  norm_num [abs_le,mul_div_assoc] at hd
  constructor <;> linarith only [hd.1,hd.2]

theorem jet_inside (hu : Host u) : m2 u ∈ domain (record 0) :=
  (jet_distance hu).trans (by norm_num : (1:ℝ)/4 ≤ 1)

theorem anchor (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f)
    (h : residual u 0 (m2 u) = 0) : f 0 = m2 u := by
  have ht : (0:ℝ) ∈ BranchPatches.interval 0 := by norm_num [BranchPatches.interval,BranchPatches.node]
  obtain ⟨hx,hr⟩ := hf.2 0 (by decide) _ ht
  exact unique (pass ⟨0,by decide⟩) (hi _ (by decide : 0<128)) ht hx (jet_inside hu) hr h

/-- An oriented local M2 germ with the specified normalized asymptote
must agree with the graph near onset. This uses no local uniqueness oracle. -/
theorem identify_normalized (hu : Host u) (hi : Inputs (residual u)) (hf : Graph (residual u) f)
    {g : ℝ → V}
    (hg : ∀ᶠ b in 𝓝[>] (0:ℝ), q (model u b) (g b) = reflect (g b) ∧ 0 < projection u (g b))
    (hl : Tendsto (fun b => inverse u b (g b)) (𝓝[>] 0) (𝓝 (m2 u))) :
    branch u f =ᶠ[𝓝[>] 0] g := by
  have hx := hl.eventually (Metric.ball_mem_nhds (m2 u) (by norm_num : (0:ℝ)<1/2))
  have ht : ∀ᶠ b in 𝓝[>] (0:ℝ), b < 1/25600 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/25600)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hg,hx,ht,self_mem_nhdsWithin] with b hb hy hs hm
  have hp : 0 < b := hm
  have he : b ∈ BranchPatches.interval 0 := by norm_num [BranchPatches.interval,BranchPatches.node]; exact ⟨hp.le,hs.le⟩
  have hw : inverse u b (g b) ∈ domain (record 0) := by
    change dist (inverse u b (g b)) (center (record 0)) ≤ 1
    change dist (inverse u b (g b)) (m2 u) < 1/2 at hy
    linarith only [hy,jet_distance hu,dist_triangle (inverse u b (g b)) (m2 u) (center (record 0))]
  have hn : 0 < ν (inverse u b (g b)) := by rw [inverse_nu]; exact div_pos hp (pow_pos hb.2 _)
  have hh := chart_inverse hu hp hb.2
  have hr : residual u b (inverse u b (g b)) = 0 := by rw [equivalent hp hn,hh]; exact hb.1
  obtain ⟨hz,hv⟩ := hf.2 0 (by decide) _ he
  rw [branch,unique (pass ⟨0,by decide⟩) (hi _ (by decide : 0<128)) he hz hw hv hr,hh]

end TriOctagon.ABC
