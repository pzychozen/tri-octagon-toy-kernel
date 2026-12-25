module

public import TriOctagon.FrozenFields
public import Mathlib.Analysis.Calculus.DerivativeTest

/-! Uniqueness under the GM01 decay condition. Uses only the actual three
coordinate derivatives, without an assumed fundamental solution. -/
@[expose] public section
noncomputable section
namespace TriOctagon.DecayLaw
open Stores Decay FieldWork FrozenFields Filter Topology
open scoped ContDiff

theorem along {f : Scalar} (hf : ContDiff ℝ ∞ f) (x : V) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • axis i)) (d i f (x + t • axis i)) t := by
  have hd : HasDerivAt (fun s : ℝ => x + s • axis i) (axis i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (axis i)).const_add x
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd)

theorem axis_max {f : Scalar} (hf : ContDiff ℝ ∞ f) {x : V}
    (hm : IsLocalMax f x) (i : Fin 3) : d i (d i f) x ≤ 0 := by
  let g (t : ℝ) := f (x + t • axis i)
  have h : IsLocalMax g 0 := by
    have ht : Tendsto (fun t : ℝ => x + t • axis i) (𝓝 0) (𝓝 x) := by
      simpa [ContinuousAt] using (show Continuous (fun t : ℝ => x + t • axis i) by fun_prop).continuousAt (x := 0)
    filter_upwards [ht.eventually hm] with t ht'
    simpa [g] using ht'
  have h' : deriv g = fun t : ℝ => d i f (x + t • axis i) :=
    funext fun t => (along hf x i t).deriv
  have eq : deriv (deriv g) 0 = d i (d i f) x := by
    rw [h']
    simpa using (along (d_smooth hf i) x i 0).deriv
  by_contra! hp
  have hp' := isLocalMin_of_deriv_deriv_pos (eq.symm ▸ hp : deriv (deriv g) 0 > 0)
    h.deriv_eq_zero (along hf x i 0).continuousAt
  have he : g =ᶠ[𝓝 0] (fun _ => g 0) := by
    filter_upwards [h, hp'] with t h₁ h₂ using le_antisymm h₁ h₂
  have hz := he.deriv.deriv_eq
  simp [eq] at hz
  exact hp.ne' hz

def bowl (x : V) := x 0 * x 0

theorem smooth : ContDiff ℝ ∞ bowl := by unfold bowl; fun_prop

theorem bowl_lap (x : V) : lap bowl x = 2 := by
  have eq (i : Fin 3) : d i bowl = fun y => (2 * axis i 0) * y 0 := by
    funext y
    have h := hasFDerivAt_apply (𝕜 := ℝ) 0 y
    unfold d bowl
    change (fderiv ℝ ((fun f : V => f 0) * (fun f : V => f 0)) y) _ = _
    rw [(h.mul h).fderiv]
    simp
    ring
  have h₀ (i : Fin 3) : d i (fun y : V => y 0) x = axis i 0 := by
    rw [d,(hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
    rfl
  have hs : ContDiff ℝ ∞ (fun y : V => y 0) := by fun_prop
  unfold lap
  rw [eq 0,eq 1,eq 2,scale hs,scale hs,scale hs]
  norm_num [h₀,axis,Pi.single_apply]

theorem lap_add {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : V) :
    lap (fun y => f y + g y) x = lap f x + lap g x := by
  have h (i : Fin 3) : d i (fun y => f y + g y) = fun y => d i f y + d i g y :=
    funext (d_add hf hg i)
  unfold lap
  rw [h,h,h,d_add (d_smooth hf _) (d_smooth hg _),
    d_add (d_smooth hf _) (d_smooth hg _),d_add (d_smooth hf _) (d_smooth hg _)]
  ring

theorem ceiling {f : Scalar} (hf : ContDiff ℝ ∞ f)
    (hd : Tendsto f (cocompact V) (𝓝 0)) (hl : ∀ x, lap f x = 0) (x : V) : f x ≤ 0 := by
  by_contra! hp
  let K := {y | f x / 2 ≤ f y}
  have hx : x ∈ K := by change f x / 2 ≤ f x; linarith
  obtain ⟨C,hC,hs⟩ := mem_cocompact.mp (hd.eventually (gt_mem_nhds (half_pos hp)))
  have hk : IsCompact K := by
    apply hC.of_isClosed_subset (isClosed_le continuous_const hf.continuous)
    intro y hy
    by_contra hw
    exact (not_lt.mpr hy) (hs (show y ∈ Cᶜ from hw))
  obtain ⟨z,hz,hz'⟩ := hk.exists_isMaxOn ⟨x,hx⟩ smooth.continuous.continuousOn
  have bn (w : V) : 0 ≤ bowl w := mul_self_nonneg _
  let ε := f x / 2 / (bowl z + 1)
  have he : 0 < ε := by unfold ε; have := bn z; positivity
  have heq : ε * (bowl z + 1) = f x / 2 := div_mul_cancel₀ _ (by linarith [bn z])
  let g (y : V) := f y + ε * bowl y
  have hg : ContDiff ℝ ∞ g := hf.add (contDiff_const.mul smooth)
  obtain ⟨w, hw, hm⟩ := hk.exists_isMaxOn ⟨x,hx⟩ hg.continuous.continuousOn
  have hi : f x / 2 < f w := by
    have h₁ : f x + ε * bowl x ≤ f w + ε * bowl w := hm hx
    have h₂ := mul_le_mul_of_nonneg_left (show bowl w ≤ bowl z from hz' hw) he.le
    nlinarith [mul_nonneg he.le (bn x)]
  have hw' : K ∈ 𝓝 w := by
    filter_upwards [hf.continuous.continuousAt (x := w) (lt_mem_nhds hi)] with t ht
    exact le_of_lt ht
  have hm' := hm.isLocalMax hw'
  have h₀ : lap g w ≤ 0 := by
    unfold lap
    linarith [axis_max hg hm' 0,axis_max hg hm' 1,axis_max hg hm' 2]
  unfold g at h₀
  rw [lap_add hf (contDiff_const.mul smooth),hl,
    scale_lap smooth,bowl_lap] at h₀
  linarith

theorem unique {f g : Scalar} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (df : Tendsto f (cocompact V) (𝓝 0)) (dg : Tendsto g (cocompact V) (𝓝 0))
    (hl : ∀ x, lap f x = lap g x) : f = g := by
  have bound {a b : Scalar} (sa : ContDiff ℝ ∞ a) (sb : ContDiff ℝ ∞ b)
      (da : Tendsto a (cocompact V) (𝓝 0)) (db : Tendsto b (cocompact V) (𝓝 0))
      (eq : ∀ x, lap a x = lap b x) (x : V) : a x ≤ b x := by
    have h := ceiling (sa.add (contDiff_const.mul sb : ContDiff ℝ ∞ (fun y => (-1:ℝ)*b y)))
      (by simpa [sub_eq_add_neg] using da.sub db) (fun y => by
        rw [lap_add sa (contDiff_const.mul sb),scale_lap sb,eq];ring) x
    linarith
  exact funext fun x => le_antisymm (bound hf hg df dg hl x)
    (bound hg hf dg df (fun y => (hl y).symm) x)

/-- Two smooth static fields with the same divergence and curl and zero
far limits must coincide everywhere, including on the source supports. -/
theorem magnetic {B H : Vector}
    (sb : ∀ i, ContDiff ℝ ∞ (comp B i)) (sh : ∀ i, ContDiff ℝ ∞ (comp H i))
    (db : ∀ i, Tendsto (comp B i) (cocompact V) (𝓝 0))
    (dh : ∀ i, Tendsto (comp H i) (cocompact V) (𝓝 0))
    (hd : BoundCurrent.div B = BoundCurrent.div H) (hc : curl B = curl H) :
    B = H := by
  have e (i : Fin 3) : comp B i = comp H i := by
    apply unique (sb i) (sh i) (db i) (dh i)
    intro x
    have hb := curl_curl sb x i
    rw [hd,hc,curl_curl sh] at hb
    linarith
  exact funext fun x => funext fun i => congrFun (e i) x

end TriOctagon.DecayLaw
