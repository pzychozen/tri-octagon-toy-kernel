module

public import TriOctagon.ABCAttracting

/-! Any invertible change of quotient coordinates is admissible in the
local contraction test. The basis is fixed for each parameter. Both
native limits inherit one common rotation from the two-step trap. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology Alternating Symmetry
open Strip (V reflect)
open BranchChart (q slice proj)
open scoped ComplexConjugate

variable {p : Model} {y : V} {L : V →L[ℝ] V} {k : ℝ}

theorem metric_control {f : V → V} (hy : f y = y) (hd : HasFDerivAt f L y)
    (E : V ≃L[ℝ] V) (hk : 0 ≤ k) (hk' : k < 1)
    (he : ∀ v, ‖E.symm (L (E v))‖ ≤ k * ‖v‖) :
    ∀ᶠ v in 𝓝 y, ‖E.symm (f v-y)‖ ≤ ((k+1)/2)*‖E.symm (v-y)‖ := by
  let A := E.symm.toContinuousLinearMap.comp (L.comp E.toContinuousLinearMap)
  have hA : ‖A‖ < (k+1)/2 := (A.opNorm_le_bound hk he).trans_lt (by linarith)
  have hf : HasFDerivAt f L (E (E.symm y)) := by rw [E.apply_symm_apply]; exact hd
  have hg : HasFDerivAt (E.symm ∘ f ∘ E) A (E.symm y) :=
    E.symm.hasFDerivAt.comp _ (hf.comp _ E.hasFDerivAt)
  filter_upwards [E.symm.continuous.continuousAt.eventually (StripLift.control hg hA)]
    with v hv
  simpa only [Function.comp_apply,E.apply_symm_apply,hy,map_sub] using hv

theorem metric_trap (hu : 0 < p.u 0) (hc : Exchanged p (slice p.u y))
    (hd : HasFDerivAt (reflect ∘ q p) L y)
    (E : V ≃L[ℝ] V) (hk : 0 ≤ k) (hk' : k < 1)
    (he : ∀ v, ‖E.symm (L (E v))‖ ≤ k * ‖v‖) :
    ∃ U δ K r, Trap p (slice p.u y) U δ K r ∧
      ∀ᶠ x in 𝓝 (slice p.u y), gauge p x ∈ U := by
  let f := reflect ∘ q p
  let b := (k+1)/2
  have hb : 0 ≤ b := by unfold b; linarith
  have hb' : b < 1 := by unfold b; linarith
  have hb₁ := metric_control (exchange_fixed hu hc) hd E hk hk' he
  have hs : DifferentiableAt ℝ (slice p.u) y :=
    (smooth_slice p.u).differentiable (by simp) y
  let M := ‖fderiv ℝ (slice p.u) y‖+1
  have hm : ‖fderiv ℝ (slice p.u) y‖ < M := lt_add_one _
  let D := ‖E.toContinuousLinearMap‖+1
  have hm' : 0 < M := by unfold M; positivity
  have hd' : 0 < D := by unfold D; positivity
  have hbound (v : V) : ‖v‖ ≤ D*‖E.symm v‖ := by
    have h := E.toContinuousLinearMap.le_opNorm (E.symm v)
    rw [ContinuousLinearEquiv.coe_coe,E.apply_symm_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_of_lt (lt_add_one _)) (norm_nonneg _))
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp
    ((hs.continuousAt.eventually (StripLift.valid hc)).and
      ((StripLift.control hs.hasFDerivAt hm).and hb₁))
  let B : Set V := {v | D*‖E.symm (v-y)‖ < a}
  have hmem : B ∈ 𝓝 y := by
    have ht : Continuous (fun v => D*‖E.symm (v-y)‖) := by fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds (by simpa using ha))
  have hdist (v : V) (hB : v ∈ B) : dist v y < a := by
    rw [dist_eq_norm]
    exact (hbound _).trans_lt hB
  have hstep (v : V) (hB : v ∈ B) : ‖E.symm (f v-y)‖ ≤ b * ‖E.symm (v-y)‖ :=
    (h (hdist v hB)).2.2
  have hstay (v : V) (hB : v ∈ B) : f v ∈ B := by
    have ht := (hstep v hB).trans (mul_le_of_le_one_left (norm_nonneg _) hb'.le)
    exact (mul_le_mul_of_nonneg_left ht hd'.le).trans_lt hB
  let U := slice p.u '' B
  let δ := fun x => ‖E.symm (proj p.u x-y)‖
  refine ⟨U,δ,M*D,b*b,?_,?_⟩
  · refine ⟨hc,⟨y,mem_of_mem_nhds hmem,rfl⟩,?_,?_,?_,?_,?_,?_,by positivity,
      ?_,⟨by positivity,by nlinarith⟩⟩
    · rintro _ ⟨v,hv',rfl⟩; exact (h (hdist v hv')).1.1
    · rintro _ ⟨v,hv',rfl⟩; exact (h (hdist v hv')).1.2.1
    · rintro _ ⟨v,hv',rfl⟩; exact (h (hdist v hv')).1.2.2.1
    · rintro _ ⟨v,hv',rfl⟩; exact (h (hdist v hv')).1.2.2.2
    · rintro _ ⟨v,hv',rfl⟩
      exact ⟨f (f v),hstay _ (hstay v hv'),(reflected_twice hu v).symm⟩
    · rintro _ ⟨v,hv',rfl⟩
      simp only [δ,BranchChart.read_slice hu,mul_assoc]
      exact (h (hdist v hv')).2.1.trans (mul_le_mul_of_nonneg_left (hbound _) hm'.le)
    · rintro _ ⟨v,hv',rfl⟩
      simp only [δ,reflected_twice hu,BranchChart.read_slice hu,mul_assoc]
      exact (hstep _ (hstay v hv')).trans (mul_le_mul_of_nonneg_left (hstep v hv') hb)
  · have ha' : Alternating.anchor p (slice p.u y) ≠ 0 := by
      obtain ⟨c,hc',he'⟩ := hc.slice
      rw [he']
      positivity
    have hg : ContinuousAt (gauge p) (slice p.u y) := by
      have ht := (phase_diff ha').continuousAt
      apply continuousAt_pi.mpr
      intro i
      exact (Complex.continuous_conj.continuousAt.comp ht).mul (continuous_apply i).continuousAt
    have ht := ((smooth_proj p.u).continuous.continuousAt.comp hg).tendsto
    simp only [Function.comp_apply,fixed hc.slice,BranchChart.read_slice hu] at ht
    filter_upwards [ht.eventually hmem] with x hx
    exact ⟨proj p.u (gauge p x),hx,project_gauge hu x⟩

theorem metric_lift (hu : 0 < p.u 0) (hc : Exchanged p (slice p.u y))
    (hd : HasFDerivAt (reflect ∘ q p) L y)
    (E : V ≃L[ℝ] V) (hk : 0 ≤ k) (hk' : k < 1)
    (he : ∀ v, ‖E.symm (L (E v))‖ ≤ k * ‖v‖) :
    Attracting p (slice p.u y) := by
  obtain ⟨U,δ,K,r,ht,hm⟩ := metric_trap hu hc hd E hk hk' he
  have ha : Continuous (Alternating.anchor p) := by unfold Alternating.anchor; fun_prop
  have hn : Alternating.anchor p (slice p.u y) ≠ 0 := by
    obtain ⟨a,h₁,h₂⟩ := hc.slice
    rw [h₂]
    positivity
  filter_upwards [hm,ha.continuousAt.eventually_ne hn] with x hx h₀
  exact ht.limit (y:=fun n => (F p ∘ F p)^[n] x)
    (fun n => Function.iterate_succ_apply' _ _ _) h₀ hx

end TriOctagon.ABC
