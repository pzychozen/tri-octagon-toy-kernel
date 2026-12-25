module

public import TriOctagon.D1Factors

/-! D1 (D28)–(D30) for the actual selected analytic branch. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology Asymptotics

def reflect (c : Site) (p : Param) : Param := (p.1,swap c p.2)

theorem reflect_zero (h : ℝ) (c : Site) : reflect c (h,0) = (h,0) := rfl
theorem reflect_continuous (c : Site) : Continuous (reflect c) := by
  unfold reflect swap
  fun_prop

theorem reflect_sign (x : Vec) (c : Site) : A (swap c x) = -A x := by
  have hi : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases hi with rfl|rfl|rfl
  · change (x 0-x 2)*(x 2-x 1)*(x 1-x 0) = _
    unfold A; ring
  · change (x 1-x 0)*(x 0-x 2)*(x 2-x 1) = _
    unfold A; ring
  · change (x 2-x 1)*(x 1-x 0)*(x 0-x 2) = _
    unfold A; ring

theorem dense_generic (p : Param) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, A (p+t • ((0,ray 1) : Param)).2 ≠ 0 := by
  have h₁ : gap 0 1 (0,ray 1) ≠ 0 := by norm_num [gap,ray]
  have h₂ : gap 1 2 (0,ray 1) ≠ 0 := by
    norm_num [gap,ray,show (2:Site) ≠ 1 by decide,show (2:Site) ≠ 0 by decide]
  have h₃ : gap 2 0 (0,ray 1) ≠ 0 := by
    norm_num [gap,ray,show (2:Site) ≠ 1 by decide,show (2:Site) ≠ 0 by decide]
  filter_upwards [off_plane p h₁,off_plane p h₂,off_plane p h₃] with t h₄ h₅ h₆
  exact mul_ne_zero (mul_ne_zero h₄ h₅) h₆

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown} {h : ℝ}

theorem local_flip (hf : Family δ ρ r y) (hh : h ∈ rangeH) (c : Site) :
    ∀ᶠ p in 𝓝 (h,(0:Vec)), (y (reflect c p)).2 = -(y p).2 := by
  have hc := (reflect_continuous c).tendsto (h,0)
  rw [reflect_zero] at hc
  have hs := hf.local_solution h hh
  filter_upwards [hs,hc.eventually hs] with p hp hr
  have hm : y (reflect c p) = mirror c (y p) := by
    apply hr.2.2.2.2 _ ((mirror_norm _ _).trans_lt hp.2.1)
    rw [reflect,residual_swap,hp.2.2.1]
    ext i <;> simp [mirror,reverse]
  rw [hm]
  rfl

theorem rate_factor (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    AnalyticAt ℝ (dividedRate y) (h,0) ∧
      ∀ᶠ p in 𝓝 (h,(0:Vec)), (y p).2 = A p.2 * dividedRate y p := by
  have ha := ((hf.local_solution h hh).self_of_nhds).1
  have hv : AnalyticAt ℝ (fun p => (y p).2) (h,0) :=
    ((ContinuousLinearMap.snd ℝ Tri ℝ).analyticAt _).comp ha
  apply factor_all hv
  intro i j hij
  unfold Vanish
  filter_upwards [local_flip hf hh (i+j)] with p hp
  intro he
  have heq : reflect (i+j) p = p := Prod.ext rfl (swap_equal (sub_eq_zero.mp he) hij)
  rw [heq] at hp
  linarith

theorem factor_symmetry (hf : Family δ ρ r y) (hh : h ∈ rangeH) (c : Site) :
    ∀ᶠ p in 𝓝 (h,(0:Vec)), dividedRate y (reflect c p) = dividedRate y p := by
  obtain ⟨ha,he⟩ := rate_factor hf hh
  have hc := (reflect_continuous c).tendsto (h,0)
  rw [reflect_zero] at hc
  have hu : ∀ᶠ p in 𝓝 (h,(0:Vec)), A p.2 ≠ 0 →
      dividedRate y (reflect c p) = dividedRate y p := by
    filter_upwards [local_flip hf hh c,he,hc.eventually he] with p hm hp hr
    intro hn
    have hs : A (reflect c p).2 = -A p.2 := reflect_sign _ _
    rw [hm,hp,hs,neg_mul] at hr
    exact mul_left_cancel₀ hn (neg_inj.mp hr).symm
  filter_upwards [eventually_eventually_nhds.mpr hu,ha.eventually_analyticAt,
    hc.eventually ha.eventually_analyticAt] with p hp ha₀ ha₁
  have ht := direction p (0,ray 1)
  apply tendsto_nhds_unique (ha₁.continuousAt.tendsto.comp ((reflect_continuous c).continuousAt.tendsto.comp ht))
  refine (ha₀.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [ht.eventually hp,dense_generic p] with t h₁ h₂
  exact (h₁ h₂).symm

theorem uniform_division (hf : Family δ ρ r y) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : Vec, ‖x‖ < d → ∀ h ∈ rangeH,
      AnalyticAt ℝ (dividedRate y) (h,x) ∧ rate y h x = A x * dividedRate y (h,x) ∧
      ∀ c, dividedRate y (h,swap c x) = dividedRate y (h,x) := by
  have hv : ∀ᶠ x in 𝓝 (0:Vec), ∀ h ∈ rangeH, AnalyticAt ℝ (dividedRate y) (h,x) ∧
      rate y h x = A x * dividedRate y (h,x) ∧
      ∀ c, dividedRate y (h,swap c x) = dividedRate y (h,x) := by
    apply (show IsCompact rangeH from isCompact_Icc).eventually_forall_of_forall_eventually
    intro t ht
    obtain ⟨ha,he⟩ := rate_factor hf ht
    exact (continuous_swap.tendsto ((0:Vec),t)).eventually
      (ha.eventually_analyticAt.and (he.and (eventually_all.mpr (factor_symmetry hf ht))))
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp hv
  exact ⟨d,hd,fun x hx => hh (by simpa using hx)⟩

theorem ray_swap (t : ℝ) : swap 2 (ray t) = ray (-t) := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl <;>
    simp [swap,ray,show (2:Site)-1 = 1 by decide,show (2:Site) ≠ 1 by decide,
      show (2:Site) ≠ 0 by decide]

theorem ray_zero : ray 0 = 0 := by funext i; simp [ray]

theorem ray_expansion (hf : Family δ ρ r y) (hh : h ∈ rangeH) :
    ((fun t => rate y h (ray t) - 2*dividedRate y (h,0)*t^3) =O[𝓝 0] (fun t : ℝ => t^5)) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), rate y h (ray (-t)) = -rate y h (ray t) := by
  let p (t : ℝ) : Param := (h,ray t)
  have hp : AnalyticAt ℝ p 0 := by
    apply ContDiffAt.analyticAt
    refine ContDiffAt.prodMk contDiffAt_const (contDiffAt_pi.mpr ?_)
    intro i
    unfold ray
    split_ifs <;> fun_prop
  have he : p 0 = (h,0) := by simp [p,ray_zero]
  have ht : Tendsto p (𝓝 0) (𝓝 (h,0)) := by rw [← he]; exact hp.continuousAt.tendsto
  obtain ⟨ha,hf'⟩ := rate_factor hf hh
  have hv : AnalyticAt ℝ (fun t => dividedRate y (p t)) 0 :=
    (show AnalyticAt ℝ (dividedRate y) (p 0) by rw [he]; exact ha).comp hp
  have hi : ∀ᶠ t in 𝓝 (0:ℝ), dividedRate y (p (-t)) = dividedRate y (p t) := by
    filter_upwards [ht.eventually (factor_symmetry hf hh 2)] with t hs
    simpa only [reflect,p,ray_swap] using hs
  constructor
  · have hb := ((isBigO_refl (fun t : ℝ => t^3) (𝓝 0)).mul (flat_even hv hi)).const_mul_left 2
    refine hb.congr' ?_ (Eventually.of_forall fun t => by ring)
    filter_upwards [ht.eventually hf'] with t hs
    change rate y h (ray t) = A (ray t) * dividedRate y (p t) at hs
    rw [hs,he,(ray_factor t).2]
    ring
  · filter_upwards [ht.eventually (local_flip hf hh 2)] with t hs
    simpa only [reflect,p,ray_swap,rate] using hs

end TriOctagon.D1
