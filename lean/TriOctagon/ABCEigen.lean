module

public import TriOctagon.ABCImplicitLocal
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The smooth, normalized left eigenpair at a simple neutral direction

The transverse estimate is required only at the reference parameter.
Adding a rank-one term to the difference from the identity makes this
difference invertible, which also removes its dual kernel.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology
open Strip (V)
open scoped ContDiff

variable {P : V →L[ℝ] ℝ} {e₀ : V} {J : ℝ → V →L[ℝ] V}

namespace LeftMode

abbrev Dual := V →L[ℝ] ℝ
abbrev X := ℝ × Dual × ℝ

def pair_chart (J : ℝ → V →L[ℝ] V) (e₀ : V) (p : X) : X :=
  (p.1, p.2.1.comp (J p.1) - p.2.2 • p.2.1, p.2.1 e₀)

theorem invariant (he : P e₀ = 1) (h0 : J 0 e₀ = e₀)
    (hstable : ∀ v : V, P v = 0 → P (J 0 v) = 0 ∧ ‖J 0 v‖ ≤ (9/10:ℝ)*‖v‖) (v : V) :
    P (J 0 v) = P v := by
  have h := (hstable (v - P v • e₀) (by simp [he])).1
  simpa only [map_sub,map_smul,h0,he,smul_eq_mul,mul_one,sub_eq_zero] using h

theorem dual_kernel (he : P e₀ = 1) (h0 : J 0 e₀ = e₀)
    (hstable : ∀ v : V, P v = 0 → P (J 0 v) = 0 ∧ ‖J 0 v‖ ≤ (9/10:ℝ)*‖v‖)
    (L : Dual) (r : ℝ) (hL : L e₀ = 0)
    (hr : L.comp (J 0) - (L + r • P) = 0) :
    L = 0 ∧ r = 0 := by
  have hq (v : V) : L (J 0 v) - (L v + r * P v) = 0 := by
    exact DFunLike.congr_fun hr v
  have hr0 : r = 0 := by simpa [h0,he,hL] using hq e₀
  let B := J 0 - ContinuousLinearMap.id ℝ V + P.smulRight e₀
  have hinj : Function.Injective B.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change J 0 v - v + P v • e₀ = 0 at hv
    have hp : P v = 0 := by
      simpa [invariant he h0 hstable,he] using congrArg P hv
    have hj : J 0 v = v := by simpa [hp,sub_eq_zero] using hv
    have hb := (hstable v hp).2
    rw [hj] at hb
    exact norm_eq_zero.mp (by linarith [norm_nonneg v])
  refine ⟨?_,hr0⟩
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := LinearMap.injective_iff_surjective.mp hinj x
  change L (J 0 v - v + P v • e₀) = 0
  rw [map_add,map_sub,map_smul,hL,smul_zero,add_zero]
  simpa [hr0] using hq v

theorem smooth (h : ContDiffAt ℝ ∞ J 0) (P : Dual) (e₀ : V) :
    ContDiffAt ℝ ∞ (pair_chart J e₀) (0,P,1) := by
  have hl : ContDiffAt ℝ ∞ (fun p : X => p.2.1) (0,P,1) := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun p : X => p.2.2) (0,P,1) := by fun_prop
  have hj : ContDiffAt ℝ ∞ (fun p : X => J p.1) (0,P,1) :=
    h.comp (0,P,1) (f:=Prod.fst) (by fun_prop)
  exact ContDiffAt.prodMk (by fun_prop) (((hl.clm_comp hj).sub (hr.smul hl)).prodMk
    (hl.clm_apply contDiffAt_const))

/-- Once the parameter component vanishes, only the dual residual and
the normalization contribute to the directional derivative. -/
theorem vertical (J : ℝ → V →L[ℝ] V) (e₀ : V) (P L : Dual) (r : ℝ) :
    HasDerivAt (fun t : ℝ => pair_chart J e₀ (((0:ℝ),P,(1:ℝ)) + t • ((0:ℝ),L,r)))
      ((0:ℝ), L.comp (J 0) - (L + r • P), L e₀) 0 := by
  have hl : HasDerivAt (fun t : ℝ => P + t • L) L 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const L).const_add P)
  have hr : HasDerivAt (fun t : ℝ => (1:ℝ) + t • r) r 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const r).const_add (1:ℝ))
  have hp := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk
    (((hl.clm_comp (hasDerivAt_const (0:ℝ) (J 0))).sub (hr.smul hl)).prodMk
      (hl.clm_apply (hasDerivAt_const (0:ℝ) e₀)))
  simpa [pair_chart] using hp

theorem kernel (he : P e₀ = 1) (h0 : J 0 e₀ = e₀)
    (hstable : ∀ v : V, P v = 0 → P (J 0 v) = 0 ∧ ‖J 0 v‖ ≤ (9/10:ℝ)*‖v‖)
    (hd : DifferentiableAt ℝ (pair_chart J e₀) (0,P,1))
    (v : X) (h : fderiv ℝ (pair_chart J e₀) (0,P,1) v = 0) : v = 0 := by
  have hp : HasDerivAt (fun t : ℝ => ((0:ℝ),P,(1:ℝ)) + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add ((0:ℝ),P,(1:ℝ)))
  have hz := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  rw [h] at hz
  have h₁ : v.1 = 0 := by
    have hi := (ContinuousLinearMap.fst ℝ ℝ (Dual × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hz
    have hf : HasDerivAt (fun t : ℝ => 0 + t • v.1) v.1 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v.1
    exact hf.unique hi
  obtain ⟨a,L,r⟩ := v
  change a = 0 at h₁
  subst a
  have hq := (vertical J e₀ P L r).unique hz
  have hb := dual_kernel he h0 hstable L r (congrArg (fun p : X => p.2.2) hq)
    (congrArg (fun p : X => p.2.1) hq)
  exact Prod.ext rfl (Prod.ext hb.1 hb.2)

theorem pair_chart_target (J : ℝ → V →L[ℝ] V) (e₀ : V) (p : X) :
    pair_chart J e₀ p = (p.1,0,1) ↔
      p.2.1 e₀ = 1 ∧ ∀ v : V, p.2.1 (J p.1 v) = p.2.2 * p.2.1 v := by
  constructor
  · intro h
    refine ⟨congrArg (fun q : X => q.2.2) h,fun v => sub_eq_zero.mp ?_⟩
    exact congrArg (fun q : X => q.2.1 v) h
  · rintro ⟨he,h⟩
    exact Prod.ext rfl (Prod.ext (ContinuousLinearMap.ext fun v => sub_eq_zero.mpr (h v)) he)

end LeftMode

open LeftMode

/-- The left eigenfunctional and its eigenvalue continue smoothly and
uniquely near the neutral pair, with a fixed normalization on `e₀`. -/
theorem left_pair (h : ContDiffAt ℝ ∞ J 0) (he : P e₀ = 1) (h0 : J 0 e₀ = e₀)
    (hstable : ∀ v : V, P v = 0 → P (J 0 v) = 0 ∧ ‖J 0 v‖ ≤ (9/10:ℝ)*‖v‖) :
    ∃ (l : ℝ → V →L[ℝ] ℝ) (r : ℝ → ℝ), l 0 = P ∧ r 0 = 1 ∧
      ContDiffAt ℝ ∞ l 0 ∧ ContDiffAt ℝ ∞ r 0 ∧
      (∀ᶠ a in 𝓝 (0:ℝ), l a e₀ = 1 ∧ ∀ v, l a (J a v) = r a * l a v) ∧
      (∀ᶠ p in 𝓝 ((0:ℝ),P,(1:ℝ)), p.2.1 e₀ = 1 →
        (∀ v, p.2.1 (J p.1 v) = p.2.2 * p.2.1 v) → l p.1 = p.2.1 ∧ r p.1 = p.2.2) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ha := LeftMode.smooth h P e₀
  let L := fderiv ℝ (pair_chart J e₀) (0,P,1)
  have hi : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (kernel he h0 hstable (ha.differentiableAt hn)))
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (pair_chart J e₀) (e : X →L[ℝ] X) (0,P,1) :=
    (ha.differentiableAt hn).hasFDerivAt
  let F := ha.localInverse hd hn
  have hz : pair_chart J e₀ (0,P,1) = (0,0,1) := by
    apply (pair_chart_target J e₀ _).mpr
    exact ⟨he,fun v => (invariant he h0 hstable v).trans (one_mul (P v)).symm⟩
  have hf : F (0,0,1) = (0,P,1) :=
    (congrArg F hz.symm).trans (ha.localInverse_apply_image hd hn)
  have hs : ContDiffAt ℝ ∞ F (0,0,1) := hz ▸ ha.to_localInverse hd hn
  have hw : ∀ᶠ z in 𝓝 ((0:ℝ),(0:Dual),(1:ℝ)), pair_chart J e₀ (F z) = z := by
    rw [← hz]
    exact (ha.hasStrictFDerivAt hd hn).eventually_right_inverse
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => F (t,0,1)) 0 :=
    hs.comp 0 (f:=fun t => (t,0,1)) (by fun_prop)
  refine ⟨fun t => (F (t,0,1)).2.1,fun t => (F (t,0,1)).2.2,
    congrArg (fun q : X => q.2.1) hf,congrArg (fun q : X => q.2.2) hf,
    ht.snd.fst,ht.snd.snd,?_,?_⟩
  · have hline : Tendsto (fun t => (t,(0:Dual),(1:ℝ))) (𝓝 (0:ℝ)) (𝓝 (0,0,1)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hline.eventually hw] with t ht'
    have h₁ : (F (t,0,1)).1 = t := congrArg Prod.fst ht'
    have hq := (pair_chart_target J e₀ (F (t,0,1))).mp (by rw [h₁]; exact ht')
    rw [h₁] at hq
    exact hq
  · filter_upwards [(ha.hasStrictFDerivAt hd hn).eventually_left_inverse] with p hp
    intro hb hc
    have hq : F (pair_chart J e₀ p) = p := hp
    rw [(pair_chart_target J e₀ p).mpr ⟨hb,hc⟩] at hq
    exact ⟨congrArg (fun q : X => q.2.1) hq,congrArg (fun q : X => q.2.2) hq⟩

end TriOctagon.ABC
