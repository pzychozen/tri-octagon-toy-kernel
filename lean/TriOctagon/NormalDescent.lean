module

public import TriOctagon.NormalSpin

/-! Strict descent of the actual native potential near the full fixed circle,
as in NPC §3. A compact sphere in a real slice replaces a Taylor remainder bound. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NormalForms
open Native Matrix Filter Topology Symmetry
open scoped ComplexConjugate

variable (p : Profile)

def directions : Set Tri := Metric.sphere 0 1 ∩ {w | (w 0).im = 0}

theorem compact_directions : IsCompact directions :=
  (isCompact_sphere _ _).inter_right (isClosed_eq (by fun_prop) continuous_const)

theorem strict_limit (h : Stable p) {w : Tri} (hw : w ∈ directions) :
    gap p 0 (full p 0 w) < gap p 0 w := by
  have hn : w ≠ 0 := by
    intro he
    have ht := hw.1
    simp [he] at ht
  have hz : im w 0 = 0 := hw.2
  rw [gap_zero,gap_zero,real_full,imag_full,phase_shift]
  by_cases ha : re w = 0
  · have hb : im w ≠ 0 := by
      intro hb
      apply hn
      funext i
      exact Complex.ext (congrFun ha i) (congrFun hb i)
    rw [ha,mulVec_zero]
    exact add_lt_add_right (phase_drop p h hb hz) _
  by_cases hb : im w = 0
  · rw [hb,mulVec_zero,smul_zero]
    exact add_lt_add_left (radial_drop p h ha) _
  exact add_lt_add (radial_drop p h ha) (phase_drop p h hb hz)

theorem continuous_stage : Continuous (stage p) := by
  unfold stage Native.pre Native.lap
  fun_prop

def regular (x : Tri) := ∀ i, x i ≠ 0 ∧ stage p x i ≠ 0

theorem open_regular : IsOpen {x | regular p x} := by
  simp only [regular,Set.ofPred_forall,Set.ofPred_and]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
    (isOpen_ne_fun ((continuous_apply i).comp (continuous_stage p)) continuous_const)

theorem base_regular : regular p (base p) := by
  intro i
  rw [stage_base]
  exact ⟨base_ne p i,base_ne p i⟩

set_option maxHeartbeats 800000 in
theorem uniform_gap (h : Stable p) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ w ∈ directions,
      regular p (point p t w) ∧ gap p t (full p t w) < gap p t w := by
  apply compact_directions.eventually_forall_of_forall_eventually
  intro w hw
  have hr : point p 0 w ∈ {x | regular p x} := by
    rw [point_zero]
    exact base_regular p
  have hreg := ((continuous_point p).continuousAt (x := (0,w))).tendsto.eventually
    ((open_regular p).eventually_mem hr)
  have hout : ContinuousAt (fun z : ℝ × Tri => gap p z.1 (full p z.1 z.2)) (0,w) :=
    (continuous_gap p).continuousAt.comp (continuous_fst.continuousAt.prodMk (continuous_full p w))
  exact hreg.and (hout.eventually_lt (continuous_gap p).continuousAt (strict_limit p h hw))

theorem slice_drop (h : Stable p) :
    ∀ᶠ x in 𝓝 (base p), (x 0).im = 0 →
      regular p x ∧ (x ≠ base p → potential p (update p x) < potential p x) := by
  have hc : Tendsto (fun x => ‖x - base p‖) (𝓝 (base p)) (𝓝 0) := by
    have hcont : Continuous (fun x => ‖x - base p‖) := by fun_prop
    simpa using hcont.continuousAt (x := base p) |>.tendsto
  filter_upwards [hc.eventually (uniform_gap p h)] with x hx
  intro hz
  by_cases h₀ : x = base p
  · exact ⟨h₀.symm ▸ base_regular p,fun hn => (hn h₀).elim⟩
  let t := ‖x - base p‖
  let w := t⁻¹ • (x - base p)
  have ht : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr h₀)
  have hw : w ∈ directions := by
    refine ⟨?_,?_⟩
    · rw [Metric.mem_sphere,dist_zero_right,show w = t⁻¹ • (x-base p) from rfl,
        norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
      exact inv_mul_cancel₀ ht.ne'
    · change (w 0).im = 0
      simp [w,base,Complex.real_smul,hz]
  have he : point p t w = x := by
    dsimp only [point,w]
    rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
  obtain ⟨hr,hg⟩ := hx w hw
  change regular p (point p t w) at hr
  rw [← he]
  refine ⟨hr,fun _ => ?_⟩
  rw [full_secant p t w (fun i => (hr i).2)]
  have hlt := mul_lt_mul_of_pos_left hg (sq_pos_of_pos ht)
  change t^2*gap p t (full p t w) < t^2*gap p t w at hlt
  rw [← potential_secant,← potential_secant] at hlt
  linarith only [hlt]

def circle : Set Tri := {x | ∃ c : ℂ, ‖c‖ = 1 ∧ x = rotate c (base p)}

theorem base_fixed : update p (base p) = base p := by
  have h := full_secant p 0 0 (by rw [point_zero]; exact fun i => (base_regular p i).2)
  simpa only [point_zero] using h

theorem circle_fixed {x : Tri} (hx : x ∈ circle p) : update p x = x := by
  obtain ⟨c,hc,rfl⟩ := hx
  rw [update,step_rotate _ _ _ _ _ hc (fun i => (base_regular p i).2)]
  exact congrArg (rotate c) (base_fixed p)

theorem potential_rotate (x : Tri) {c : ℂ} (hc : ‖c‖ = 1) :
    potential p (rotate c x) = potential p x := by
  simp [potential,well,graphSq,NPC.edge,rotate,← mul_sub,hc]

theorem regular_rotate {x : Tri} (hx : regular p x) {c : ℂ} (hc : ‖c‖ = 1) :
    regular p (rotate c x) := by
  have hn : c ≠ 0 := norm_ne_zero_iff.mp (by simp [hc])
  intro i
  rw [stage,pre_rotate _ _ _ _ hc]
  exact ⟨mul_ne_zero hn (hx i).1, mul_ne_zero hn (hx i).2⟩

def slice (x : Tri) := rotate (conj (Bearings.anchor x)) x

theorem anchored {x : Tri} (hx : x 0 ≠ 0) :
    ‖Bearings.anchor x‖ = 1 ∧ rotate (Bearings.anchor x) (slice x) = x ∧
      (slice x 0).im = 0 := by
  have ha : ‖Bearings.anchor x‖ = 1 := by
    rw [Bearings.anchor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr hx)]
  refine ⟨ha,?_,?_⟩
  · funext i
    rw [rotate,slice,rotate,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,ha]
    simp
  · rw [slice,rotate,Bearings.anchor,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_div,Complex.ofReal_im]

theorem slice_circle {x : Tri} (hx : x ∈ circle p) : slice x = base p := by
  obtain ⟨c,hc,rfl⟩ := hx
  have ha : Bearings.anchor (base p) = 1 := by
    simp [Bearings.anchor,base,Complex.norm_real,abs_of_pos (p.pos 0),(p.pos 0).ne']
  funext i
  rw [slice,Bearings.anchor_rotate _ hc,ha,mul_one,rotate,rotate,← mul_assoc,Complex.conj_mul',hc]
  simp

theorem continuous_slice {x : Tri} (hx : x 0 ≠ 0) : ContinuousAt slice x := by
  have ha : ContinuousAt Bearings.anchor x :=
    (continuous_apply 0).continuousAt.div
      (Complex.continuous_ofReal.comp (continuous_apply 0).norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.mpr hx)
  rw [continuousAt_pi]
  exact fun i => ha.conj.mul (continuous_apply i).continuousAt

/-- Regular open neighborhood of the entire fixed circle, with strict descent
off the circle. No bound on the size of this neighborhood is asserted. -/
theorem local_descent (h : Stable p) :
    ∃ U : Set Tri, IsOpen U ∧ circle p ⊆ U ∧
      (∀ x ∈ U, regular p x ∧ (x ∉ circle p → potential p (update p x) < potential p x)) ∧
      ∀ x ∈ circle p, update p x = x := by
  let good := {x : Tri | regular p x ∧
    (x ∉ circle p → potential p (update p x) < potential p x)}
  refine ⟨interior good,isOpen_interior,?_,fun _ hx => interior_subset hx,
    fun _ hx => circle_fixed p hx⟩
  intro x hx
  have hr : regular p x := by
    obtain ⟨c,hc,rfl⟩ := hx
    exact regular_rotate p (base_regular p) hc
  have ht : Tendsto slice (𝓝 x) (𝓝 (base p)) := by
    rw [← slice_circle p hx]
    exact (continuous_slice (hr 0).1).tendsto
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y in 𝓝 x, y ∈ good
  filter_upwards [ht.eventually (slice_drop p h), (continuous_apply 0).continuousAt.eventually_ne
    (hr 0).1] with y hy hy₀
  obtain ⟨hc,he,hz⟩ := anchored hy₀
  obtain ⟨hs,hd⟩ := hy hz
  refine ⟨he ▸ regular_rotate p hs hc, fun hn => ?_⟩
  have hn' : slice y ≠ base p := fun he' =>
    hn ⟨_,hc,he.symm.trans (congrArg (rotate (Bearings.anchor y)) he')⟩
  have hk := step_rotate p.ε p.g p.l p.k (slice y) hc (fun i => (hs i).2)
  rw [he] at hk
  rw [update,hk,potential_rotate p _ hc]
  exact (hd hn').trans_eq ((potential_rotate p (slice y) hc).symm.trans (congrArg (potential p) he))

end TriOctagon.NormalForms
