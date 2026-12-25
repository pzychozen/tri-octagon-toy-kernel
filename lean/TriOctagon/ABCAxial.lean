module

public import TriOctagon.ABCCycle

/-! Paper G, M2. Leading terms of the actual signed channel readouts
along the local positive germ. The cubic residual is factored before
taking the limit, which also gives the signs on both native points. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Alternating Readouts
open BranchChart (slice)
open Strip (V)

def Leading (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousAt r 0 ∧ ∀ a, f a = a*c + a^3*r a

variable {f g : ℝ → ℝ} {c d : ℝ}

theorem Leading.add (hf : Leading f c) (hg : Leading g d) :
    Leading (fun a => f a + g a) (c+d) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,k⟩ := hg
  exact ⟨_,hr.add hs,fun a => by simp only [h,k,Pi.add_apply]; ring⟩

theorem Leading.sub (hf : Leading f c) (hg : Leading g d) :
    Leading (fun a => f a - g a) (c-d) := by
  obtain ⟨r,hr,h⟩ := hf
  obtain ⟨s,hs,k⟩ := hg
  exact ⟨_,hr.sub hs,fun a => by simp only [h,k,Pi.sub_apply]; ring⟩

theorem Leading.scale (hf : Leading f c) (r : ℝ) :
    Leading (fun a => r * f a) (r*c) := by
  obtain ⟨s,hs,h⟩ := hf
  exact ⟨fun a => r*s a,continuousAt_const.mul hs,fun a => by simp only [h]; ring⟩

theorem Leading.ratio (hf : Leading f c) :
    Tendsto (fun a => f a/a) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨r,hr,h⟩ := hf
  have ht : Tendsto (fun a : ℝ => a) (𝓝 0) (𝓝 0) := tendsto_id
  have he := ((ht.pow 2).mul hr.tendsto).const_add c
  rw [zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at he
  apply (he.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hp : 0 < a := ha
  rw [h]
  field_simp

theorem Leading.positive (hf : Leading f c) (hc : 0 < c) :
    ∀ᶠ a in 𝓝[>] 0, 0 < f a := by
  filter_upwards [hf.ratio.eventually (lt_mem_nhds hc),self_mem_nhdsWithin] with a ht ha
  simpa using (lt_div_iff₀ (show 0 < a from ha)).mp ht

theorem Leading.negative (hf : Leading f c) (hc : c < 0) :
    ∀ᶠ a in 𝓝[>] 0, f a < 0 := by
  filter_upwards [hf.ratio.eventually (gt_mem_nhds hc),self_mem_nhdsWithin] with a ht ha
  simpa using (div_lt_iff₀ (show 0 < a from ha)).mp ht

variable {u : U} {s : ℝ → V} {b : ℝ → ℝ}

def channel (u : U) (s : ℝ → V) (a : ℝ) := slice u (stateAt u s a)
def radialAt (s : ℝ → V) (i : Site) (a : ℝ) := realPart (s a) i
def transverseAt (u : U) (s : ℝ → V) (i : Site) (a : ℝ) :=
  M2Series.companion u (unscale (s a) 3) i

theorem channel_real (u : U) (s : ℝ → V) (a : ℝ) (i : Site) :
    (channel u s a i).re = u i + a^2*radialAt s i a := by
  simp only [channel,slice,stateAt,radialAt,realPart,StripGraph.coord]
  split_ifs <;> rfl

theorem channel_imag (u : U) (s : ℝ → V) (a : ℝ) (i : Site) :
    (channel u s a i).im = a*(M2Series.mode u i + a^2*transverseAt u s i a) := by
  norm_num [channel,slice,stateAt,arcAt,transverseAt,M2Series.mode_repr,M2Series.companion]
  ring

theorem Germ.side (hs : Germ u s) (i j : Site) :
    Leading (fun a => area (channel u s a i) (channel u s a j)) (val u (FlipJet.side i j)) := by
  let X := radialAt s
  let Y := transverseAt u s
  let m := M2Series.mode u
  have hc := hs.smooth.continuousAt
  have hX (i : Site) : ContinuousAt (X i) 0 := by
    unfold X radialAt realPart unscale
    exact ((continuous_apply _).continuousAt.comp hc).mul continuousAt_const
  have hY (i : Site) : ContinuousAt (Y i) 0 := by
    unfold Y transverseAt M2Series.companion unscale
    exact (((continuous_apply _).continuousAt.comp hc).mul continuousAt_const).mul continuousAt_const
  refine ⟨fun a => u i*Y j a-u j*Y i a + X i a*m j-X j a*m i +
    a^2*(X i a*Y j a-X j a*Y i a),?_,fun a => ?_⟩
  · fun_prop (disch := first | apply hX | apply hY)
  · simp only [area,channel_real,channel_imag,FlipJet.side,val_sub,val_mul,FlipJet.u,
      val_coord,X,Y,m,M2Series.mode]
    ring

theorem Germ.leading (hs : Germ u s) :
    Leading (fun a => wx (channel u s a)) (val u FlipJet.wx) ∧
    Leading (fun a => wy (channel u s a)) (val u FlipJet.wy) ∧
    Leading (fun a => gamma (channel u s a)) (val u FlipJet.gamma) := by
  have hA := hs.side 1 2
  have hB := hs.side 2 0
  have hC := hs.side 0 1
  have h₂ : val u 2 = 2 := by rw [val_nat]; norm_num
  have h₃ : val u (3:E).sqrt = √3 := by
    change √(val u 3) = _
    rw [val_nat]; norm_num
  simp only [FlipJet.wx,FlipJet.wy,FlipJet.gamma,val_add,val_mul,val_sub,val_div,h₂,h₃]
  refine ⟨?_,?_,(hA.add hB).add hC⟩
  · convert hB.sub ((hA.add hC).scale (1/2)) using 1
    · funext a; unfold wx cA cB cC; ring
    · ring
  · convert (hC.sub hA).scale (√3/2) using 1
    · funext a; unfold wy cA cC; ring
    · ring

theorem Germ.axial_signs (hs : Germ u s) (hu : Host u) :
    ∀ᶠ a in 𝓝[>] 0, 0 < wx (channel u s a) ∧ 0 < wy (channel u s a) ∧ gamma (channel u s a) < 0 := by
  obtain ⟨hx,hy,hg⟩ := hs.leading
  obtain ⟨ha,hb,hc⟩ := FlipJet.signals hu
  exact (hx.positive ha).and ((hy.positive hb).and (hg.negative hc))

theorem Germ.axial_cycle (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hb : PositiveLift s b) :
    ∀ᶠ μ in 𝓝[>] 0,
      let c := channel u s (b μ)
      let d := F (model u μ) c
      0 < wx c ∧ 0 < wy c ∧ gamma c < 0 ∧ wx d = -wx c ∧ wy d = -wy c ∧ gamma d = -gamma c := by
  filter_upwards [hb.tends.eventually (hs.axial_signs hu),
    hb.tends.eventually (hs.exchanged hu fx),hb.right] with μ hn he hm
  rw [hm] at he
  exact ⟨hn.1,hn.2.1,hn.2.2,he.reversal.2.2.2⟩

end TriOctagon.ABC
