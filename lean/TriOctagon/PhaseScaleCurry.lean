module

public import TriOctagon.PhaseScaleMatch

/-! Pass from joint complex C¹ regularity on a tube to differentiability in the seed supremum norm. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open Asymptotics
variable {K U : Set ℂ} {f : ℂ × ℂ → ℂ} {z : ℂ}

open Classical in
def sectionMap (K : Set ℂ) (f : ℂ × ℂ → ℂ) (z : ℂ) : C(K,ℂ) :=
  if h : Continuous (fun t : K => f (t,z)) then ⟨_,h⟩ else 0

theorem restriction {z : ℂ} (h : ∀ x ∈ K, ContDiffAt ℂ 1 f (x,z)) (x : K) :
    sectionMap K f z x = f (x,z) := by
  have hl : Continuous (fun t : K => f (t,z)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (h t t.2).continuousAt.comp (f:=fun y : K => ((y:ℂ),z)) (by fun_prop)
  rw [sectionMap,dite_eq_left hl]
  rfl

theorem compact_uniform [CompactSpace K] {p : ℂ → ℂ → Prop}
    (h : ∀ x : K, ∀ᶠ u in 𝓝 ((x:ℂ),(0:ℂ)), p u.1 u.2) :
    ∀ᶠ a in 𝓝 (0:ℂ), ∀ x : K, p x a := by
  have hx (x : K) : ∃ s ∈ 𝓝 x, ∀ᶠ a in 𝓝 (0:ℂ), ∀ y ∈ s, p y a := by
    have he := h x
    rw [nhds_prod_eq] at he
    obtain ⟨b,hb,d,hd,hbd⟩ := mem_prod_iff.mp he
    refine ⟨{y : K | (y:ℂ) ∈ b},continuous_subtypeVal.continuousAt.preimage_mem_nhds hb,?_⟩
    filter_upwards [hd] with a ha y hy
    exact hbd (a:=((y:ℂ),a)) ⟨hy,ha⟩
  choose s hs he using hx
  obtain ⟨v,hv⟩ := CompactSpace.elim_nhds_subcover s hs
  have hy : ∀ᶠ a in 𝓝 (0:ℂ), ∀ x ∈ (v:Set K), ∀ y ∈ s x, p y a :=
    (eventually_all_finite v.finite_toSet).mpr (fun x _ => he x)
  filter_upwards [hy] with a ha x
  have ht : x ∈ ⋃ i ∈ v, s i := by rw [hv]; trivial
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
  exact ha i j x hj

def partialZ (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := fderiv ℂ f p (0,1)

theorem locally_uniform_derivative {x : ℂ} (h : ContDiffAt ℂ 1 f (x,z)) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in 𝓝 (x,(0:ℂ)),
      ‖f (u.1,z+u.2) - f (u.1,z) - u.2 • partialZ f (u.1,z)‖ ≤ δ * ‖u.2‖ := by
  have hs := h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hy : Tendsto (fun u : ℂ × ℂ => ((u.1,z+u.2),(u.1,z))) (𝓝 (x,0)) (𝓝 ((x,z),(x,z))) := by
    simpa using (show Continuous (fun u : ℂ × ℂ => ((u.1,z+u.2),(u.1,z))) by fun_prop).tendsto (x,0)
  have hy0 : ContinuousAt (partialZ f) (x,z) :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hy' : ContinuousAt (fun u : ℂ × ℂ => partialZ f (u.1,z)) (x,0) :=
    hy0.comp (x:=(x,(0:ℂ)))
      (f:=fun u : ℂ × ℂ => (u.1,z)) (by fun_prop)
  filter_upwards [hy.eventually (hs.isLittleO.def (half_pos hd)),
    Metric.tendsto_nhds.mp hy'.tendsto (δ/2) (half_pos hd)] with u hu hv
  simp only [show (u.1,z+u.2) - (u.1,z) = u.2 • ((0,1):ℂ × ℂ) by ext <;> simp,
    map_smul,norm_smul,Prod.norm_def,norm_zero,norm_one,zero_le_one,max_eq_right,mul_one] at hu
  rw [dist_comm,dist_eq_norm] at hv
  have hh := mul_le_mul_of_nonneg_left hv.le (norm_nonneg u.2)
  have e : ‖u.2 • (partialZ f (x,z) - partialZ f (u.1,z))‖ ≤ ‖u.2‖ * (δ/2) := by
    rw [norm_smul]; exact hh
  rw [show f (u.1,z+u.2) - f (u.1,z) - u.2 • partialZ f (u.1,z) =
    f (u.1,z+u.2) - f (u.1,z) - u.2 • partialZ f (x,z) +
    u.2 • (partialZ f (x,z) - partialZ f (u.1,z)) by rw [smul_sub]; abel]
  exact (norm_add_le _ _).trans ((add_le_add hu e).trans (by apply le_of_eq; ring))

theorem holomorphic_section [CompactSpace K] (ho : IsOpen U)
    (h : ∀ z ∈ U, ∀ x ∈ K, ContDiffAt ℂ 1 f (x,z)) :
    DifferentiableOn ℂ (sectionMap K f) U := by
  intro z hz
  have hd : Continuous (fun x : K => partialZ f (x,z)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (((h z hz x x.2).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).comp
        (f:=fun t : K => ((t:ℂ),z)) (by fun_prop)
  let d : C(K,ℂ) := ⟨_,hd⟩
  suffices HasDerivAt (sectionMap K f) d z from this.differentiableAt.differentiableWithinAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro δ hp
  have hc : ∀ᶠ a in 𝓝 (0:ℂ), z+a ∈ U := by
    have h' : Tendsto (fun a => z+a) (𝓝 (0:ℂ)) (𝓝 z) := by
      simpa using (show Continuous (fun a => z+a) by fun_prop).tendsto 0
    exact h'.eventually (ho.eventually_mem hz)
  have he : ∀ᶠ a in 𝓝 (0:ℂ), ∀ x : K,
      ‖f (x,z+a) - f (x,z) - a • partialZ f (x,z)‖ ≤ δ*‖a‖ :=
    compact_uniform (K:=K) (p:=fun x a =>
      ‖f (x,z+a) - f (x,z) - a • partialZ f (x,z)‖ ≤ δ*‖a‖)
      (fun x => locally_uniform_derivative (h z hz x x.2) hp)
  filter_upwards [hc,he] with a ha hu
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  simp only [sub_apply,smul_apply,restriction (h _ ha),
    restriction (h _ hz)]
  exact hu x

end TriOctagon.PhaseScale
