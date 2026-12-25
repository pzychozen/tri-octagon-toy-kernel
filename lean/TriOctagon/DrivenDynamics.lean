module

public import TriOctagon.ExchangeLink

/-! Duhamel evolution in the original frame. The near port acts only
on the two travelling coordinates, and the far site is the weighted load. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped RealInnerProductSpace NNReal Interval

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {h : ℝ}


namespace Site
variable (d : Site E V)

def rhs (y : E) (b : V) := d.J y - d.P.adjoint (d.P y) + Real.sqrt 2 • d.P.adjoint b

theorem duhamel {x : E} {b a : Trace h V} {u : ℝ → E}
    (hu : d.Evolution x b u a) {t : ℝ} (ht : t ∈ Icc 0 h) :
    u t = d.U t x + ∫ s in (0:ℝ)..t, d.U (t-s) (d.rhs (u s) (b s)) := by
  obtain ⟨g,hg,he,_⟩ := hu
  rw [he t ht,Slab.path,map_add]
  congr 1
  erw [← (d.U t).toLinearIsometry.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with s hs
  rw [uIoc_of_le ht.1] at hs
  have hs' : s ∈ Ioc (0:ℝ) h := ⟨hs.1,hs.2.trans ht.2⟩
  change d.U t (g s) = _
  rw [hg.2 s (Ioc_subset_Icc_self hs'),forcing,indicator_of_mem hs',
    he s (Ioc_subset_Icc_self hs'),drift,addIn,← map_add,d.free.add]
  rfl

theorem regularity {x : E} {b a : Trace h V} {u : ℝ → E} (hh : 0 ≤ h)
    (hu : d.Evolution x b u a) :
    ContinuousOn u (Icc 0 h) ∧ AbsolutelyContinuousOnInterval (fun t => d.U (-t) (u t)) 0 h := by
  obtain ⟨g,hg,he,_⟩ := hu
  have ha := Slab.path_ac x hg.1
  have hc := ha.continuousOn
  rw [uIcc_of_le hh] at hc
  refine ⟨(d.free.joint.comp_continuousOn (continuousOn_id.prodMk hc)).congr he,ha.congr ?_⟩
  rw [uIcc_of_le hh]
  intro t ht
  dsimp only
  rw [he t ht,d.free.add,neg_add_cancel,d.free.zero]

theorem work_to {x : E} {b a : Trace h V} {u : ℝ → E}
    (hu : d.Evolution x b u a) {t : ℝ} (ht : t ∈ Icc 0 h) :
    ‖u t‖^2 - ‖x‖^2 = ∫ s in (0:ℝ)..t, ‖b s‖^2 - ‖a s‖^2 := by
  obtain ⟨g,hg,he,ho⟩ := hu
  have hsub : [[(0:ℝ),t]] ⊆ [[(0:ℝ),h]] := by
    rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl ht.2
  rw [he t ht,LinearIsometryEquiv.norm_map,Slab.work x (hg.1.mono_set hsub)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp ho] with s hs' hs
  rw [uIoc_of_le ht.1] at hs
  have hsh : s ∈ Ioc (0:ℝ) h := ⟨hs.1,hs.2.trans ht.2⟩
  rw [hg.2 s (Ioc_subset_Icc_self hsh),forcing,indicator_of_mem hsh,balance,hs' hsh,
    he s (Ioc_subset_Icc_self hsh),reflect]
end Site

open PeriodicExchange

/-- The receiving load uses the energy coordinate √β ζ. -/
def receiving (C : V →L[ℝ] E) (β : ℝ) : Site E V where
  U _ := LinearIsometryEquiv.refl ℝ E
  J _ := 0
  P := (Real.sqrt β)⁻¹ • C.adjoint
  free := ⟨fun _ => rfl,fun _ _ _ => rfl,continuous_snd⟩
  port := ⟨continuous_const,fun _ => inner_zero_right _,fun _ _ =>
    ⟨0,0,(LipschitzWith.const _).lipschitzOnWith,fun _ _ => by simp⟩⟩

theorem receiving_rhs (C : V →L[ℝ] E) {β : ℝ} (hb : 0 < β) (ζ : E) (c : V) :
    (receiving C β).rhs (Real.sqrt β • ζ) c =
      Real.sqrt β • (β⁻¹ • (Real.sqrt 2 • C c - C (C.adjoint ζ))) ∧
    (receiving C β).P (Real.sqrt β • ζ) = C.adjoint ζ := by
  have hu : (receiving C β).P (Real.sqrt β • ζ) = C.adjoint ζ := by
    change (Real.sqrt β)⁻¹ • (C.adjoint (Real.sqrt β • ζ)) = _
    rw [map_smul,inv_smul_smul₀ (Real.sqrt_pos.2 hb).ne']
  refine ⟨?_,hu⟩
  rw [Site.rhs,hu]
  have hq : Real.sqrt β * β⁻¹ = (Real.sqrt β)⁻¹ := by
    have hp := Real.sqrt_pos.2 hb
    field_simp
    nlinarith [Real.sq_sqrt hb.le]
  simp only [receiving,map_smul,adjoint_adjoint,smul_apply,zero_sub]
  rw [smul_smul (Real.sqrt β),hq,smul_sub,smul_comm (Real.sqrt 2)]
  abel

theorem receiving_ac (C : V →L[ℝ] E) (β : ℝ) {x : E} {b a : Trace h V} {u : ℝ → E}
    (hh : 0 ≤ h) (hu : (receiving C β).Evolution x b u a) :
    AbsolutelyContinuousOnInterval u 0 h :=
  ((receiving C β).regularity hh hu).2

variable {L : ℝ} [Fact (0 < L)]
abbrev Waves (L : ℝ) [Fact (0 < L)] := Pair (Field L) (Field L)

/-- K is the spatial isometry expressed in the two characteristic coordinates. -/
def sending (K : Waves L →ₗᵢ[ℝ] V) (κ c ε η gain scale δ n m : ℝ) : Site (Sample L) V where
  U := free c
  J := feedback (tents L ε η) (registration gain scale δ) n m
  P := κ • K.toContinuousLinearMap.comp (WithLp.sndL 2 ℝ (Pair Six Two) (Waves L))
  free := free_group c
  port := port _ _ _ _

theorem sending_damping (K : Waves L →ₗᵢ[ℝ] V) (κ c ε η gain scale δ n m : ℝ) (q : Sample L) :
    let d := sending K κ c ε η gain scale δ n m
    d.P.adjoint (d.P q) = WithLp.toLp 2 ((0 : Pair Six Two),κ^2 • q.snd) := by
  intro d
  apply ext_inner_left ℝ
  intro z
  rw [adjoint_inner_right]
  change ⟪κ • K z.snd,κ • K q.snd⟫ =
    ⟪z.fst,(0:Pair Six Two)⟫ + ⟪z.snd,κ^2 • q.snd⟫
  rw [real_inner_smul_left,real_inner_smul_right,K.inner_map_map,
    inner_zero_right,zero_add,real_inner_smul_right]
  ring

/-- Mixer from the two travelling fields to (p,r). -/
def decode (L : ℝ) [Fact (0 < L)] : Waves L →ₗᵢ[ℝ] Waves L where
  toFun q := WithLp.toLp 2 (mix q.fst q.snd, mix q.fst (-q.snd))
  map_add' u v := by
    change WithLp.toLp 2 (_,_) = WithLp.toLp 2 (mix u.fst u.snd + mix v.fst v.snd,
      mix u.fst (-u.snd) + mix v.fst (-v.snd))
    simp only [mix,WithLp.add_fst,WithLp.add_snd,neg_add,smul_add,smul_neg]
    congr 2 <;> abel
  map_smul' r u := by
    change WithLp.toLp 2 (_,_) = WithLp.toLp 2 (r • mix u.fst u.snd,
      r • mix u.fst (-u.snd))
    simp only [mix,WithLp.smul_fst,WithLp.smul_snd,← smul_neg,← smul_add,smul_comm r]
  norm_map' q := by
    have hq : ‖(WithLp.toLp 2 (mix q.fst q.snd,mix q.fst (-q.snd)))‖^2 = ‖q‖^2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
      exact mix_sq q.fst q.snd
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Work at every slab endpoint for the concrete RX force and receiving law. -/
theorem coupled (hh : 0 < h) (line : Delay H (Trace h V)) (J : Waves L →ₗᵢ[ℝ] V)
    (C : V →L[ℝ] E) (κ c ε η gain scale δ n m β : ℝ)
    (x : Node (Sample L) E H) (hx : Valid line x) :
    ∃! f, Run (sending (J.comp (decode L)) κ c ε η gain scale δ n m) (receiving C β)
      line x f ∧ ∀ k, Valid line (f k) ∧ total (f k) = total x := by
  obtain ⟨f,hf,hu⟩ := global_steps (sending (J.comp (decode L)) κ c ε η gain scale δ n m)
    (receiving C β) line hh x
  exact ⟨f,⟨hf,conserved hh hx hf⟩,fun g hg => hu g hg.1⟩

end TriOctagon.Driven
