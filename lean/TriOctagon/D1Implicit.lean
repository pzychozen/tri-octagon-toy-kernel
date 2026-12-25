module

public import TriOctagon.D1Residual
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! An analytic implicit theorem with one radius along a compact
reference set. Local inverses need only agree near the selected zero. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open Filter Topology Metric

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace P] [CompleteSpace Y]

def pack (R : P → Y → Y) (z : P × Y) := (z.1,R z.1 z.2)
def Germ (R : P → Y → Y) (p : P) (y : P → Y) :=
  y p = 0 ∧ AnalyticAt ℝ y p ∧
  (∀ᶠ z in 𝓝 (p,(0:Y)), R z.1 z.2 = 0 → y z.1 = z.2) ∧
  (∀ᶠ b in 𝓝 p, R b (y b) = 0)

theorem local_root [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]
    {R : P → Y → Y} {p : P} (hz : R p 0 = 0)
    (ha : ContDiffAt ℝ ⊤ (pack R) (p,0))
    (hi : ∀ v, fderiv ℝ (pack R) (p,0) v = 0 → v = 0) :
    ∃ y, Germ R p y := by
  let L := fderiv ℝ (pack R) (p,0)
  have hi' : Function.Injective L.toLinearMap := by
    exact LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hi)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi',LinearMap.injective_iff_surjective.mp hi'⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (pack R) (e : (P × Y) →L[ℝ] (P × Y)) (p,0) :=
    (ha.differentiableAt (by simp)).hasFDerivAt
  let f := ha.localInverse hd (by simp)
  have he : pack R (p,0) = (p,0) := Prod.ext rfl hz
  have hf : f (p,0) = (p,0) := (congrArg f he.symm).trans (ha.localInverse_apply_image hd (by simp))
  have hu : ContDiffAt ℝ ⊤ f (p,0) := he ▸ ha.to_localInverse hd (by simp)
  have hw : ∀ᶠ z in 𝓝 (p,(0:Y)), pack R (f z) = z := by
    rw [← he]
    exact (ha.hasStrictFDerivAt hd (by simp)).eventually_right_inverse
  refine ⟨fun b => (f (b,0)).2,by simp [hf],?_,?_,?_⟩
  · apply ContDiffAt.analyticAt
    exact (hu.comp p (f := fun b => (b,0)) (by fun_prop)).snd
  · filter_upwards [(ha.hasStrictFDerivAt hd (by simp)).eventually_left_inverse] with z heq
    intro hr
    have hb : f (pack R z) = z := heq
    rw [pack,hr] at hb
    exact congrArg Prod.snd hb
  · have ht : Tendsto (fun b => (b,(0:Y))) (𝓝 p) (𝓝 (p,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hw] with b hb
    have hm : (f (b,0)).1 = b := congrArg Prod.fst hb
    have hn : R (f (b,0)).1 (f (b,0)).2 = 0 := congrArg Prod.snd hb
    rw [hm] at hn
    exact hn

def Selected (R : P → Y → Y) (good : P → Y → Prop) (ρ : ℝ) (y : P → Y) (b : P) :=
  AnalyticAt ℝ y b ∧ ‖y b‖ < ρ ∧ R b (y b) = 0 ∧ good b (y b) ∧
  ∀ v, ‖v‖ < ρ → R b v = 0 → y b = v

omit [CompleteSpace P] in
theorem glue {R : P → Y → Y} {good : P → Y → Prop} {K : Set P}
    (hk : IsCompact K) (hg : ∀ p ∈ K, ∃ y, Germ R p y)
    (hr : ∀ p ∈ K, ∀ᶠ z in 𝓝 (p,(0:Y)), good z.1 z.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ y : P → Y, ∀ p ∈ K, y p = 0 ∧
      ∀ᶠ b in 𝓝 p, Selected R good ρ y b := by
  have hun : ∀ᶠ w : P × Y × Y in 𝓝 (0,0,0), ∀ p ∈ K,
      R (p+w.1) w.2.1 = 0 → R (p+w.1) w.2.2 = 0 → w.2.1 = w.2.2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨s,_,_,hu,_⟩ := hg p hp
    have h₁ : Tendsto (fun u : (P × Y × Y) × P => (u.2+u.1.1,u.1.2.1))
        (𝓝 ((0,0,0),p)) (𝓝 (p,0)) := by
      simpa using (show Continuous (fun u : (P × Y × Y) × P =>
        (u.2+u.1.1,u.1.2.1)) by fun_prop).tendsto ((0,0,0),p)
    have h₂ : Tendsto (fun u : (P × Y × Y) × P => (u.2+u.1.1,u.1.2.2))
        (𝓝 ((0,0,0),p)) (𝓝 (p,0)) := by
      simpa using (show Continuous (fun u : (P × Y × Y) × P =>
        (u.2+u.1.1,u.1.2.2)) by fun_prop).tendsto ((0,0,0),p)
    filter_upwards [h₁.eventually hu,h₂.eventually hu] with u hu₁ hu₂
    exact fun a b => (hu₁ a).symm.trans (hu₂ b)
  obtain ⟨ρ,hρ,hU⟩ := Metric.mem_nhds_iff.mp hun
  classical
  let pred (b : P) (v : Y) := ‖v‖ < ρ ∧ R b v = 0
  let y (b : P) := if h : ∃ v, pred b v then h.choose else 0
  refine ⟨ρ,hρ,y,?_⟩
  intro p hp
  obtain ⟨s,hz,hs,_,hsr⟩ := hg p hp
  have hv : Tendsto s (𝓝 p) (𝓝 0) := hz ▸ hs.continuousAt.tendsto
  have hu : ∀ᶠ b in 𝓝 p, ∀ v, ‖v‖ < ρ → R b v = 0 → s b = v := by
    filter_upwards [hsr,ball_mem_nhds p hρ,hv.eventually (ball_mem_nhds _ hρ)]
      with b h₀ hb hn
    intro v hh he
    have hm : (b-p,s b,v) ∈ ball ((0:P),(0:Y),(0:Y)) ρ := by
      rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_zero_right,dist_zero_right,dist_zero_right,
        ← dist_eq_norm]
      exact max_lt hb (max_lt (by simpa using hn) hh)
    simpa using hU hm p hp (by simpa using h₀) (by simpa using he)
  have he : y =ᶠ[𝓝 p] s := by
    filter_upwards [hsr,hu,hv.eventually (ball_mem_nhds _ hρ)] with b hr₀ hb hs₀
    have hex : ∃ v, pred b v := ⟨s b,by simpa using hs₀,hr₀⟩
    dsimp only [y]
    rw [dite_eq_left hex]
    exact (hb _ hex.choose_spec.1 hex.choose_spec.2).symm
  refine ⟨he.self_of_nhds.trans hz,?_⟩
  have ht : Tendsto (fun b => (b,s b)) (𝓝 p) (𝓝 (p,0)) := tendsto_id.prodMk_nhds hv
  filter_upwards [hu,hsr,ht.eventually (hr p hp),hv.eventually (ball_mem_nhds _ hρ),
    (hs.congr he.symm).eventually_analyticAt,he] with b hb h₀ hg₀ hn ha heq
  rw [Selected,heq]
  exact ⟨ha,by simpa using hn,h₀,hg₀,hb⟩

end TriOctagon.D1
