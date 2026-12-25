module

public import TriOctagon.ABCAttract
public import TriOctagon.ABCSmooth
public import TriOctagon.StripLift

/-! Lift local contraction of the reflected quotient to the native
two-step orbit. The neutral common phase is recovered by summing
increments, with the same limiting rotation for both endpoints. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Filter Topology Alternating Symmetry
open Strip (V reflect)
open BranchChart (q slice proj)
open scoped ComplexConjugate

variable {p : Model} {y e : V} {P : V →L[ℝ] ℝ} {L : V →L[ℝ] V} {k : ℝ}

theorem exchange_fixed (hu : 0 < p.u 0) (hc : Exchanged p (slice p.u y)) :
    (reflect ∘ q p) y = y := by
  have hm : slice p.u (reflect y) = Readouts.mirror (slice p.u y) := by
    funext i
    apply Complex.ext <;> norm_num [slice,BranchChart.reflect_coord,Readouts.mirror]
    ring
  simp only [Function.comp_apply,q,hc.eqn,← hm,BranchChart.read_slice hu,Strip.involution]

theorem project_gauge (hu : 0 < p.u 0) (x : Tri) :
    slice p.u (proj p.u (gauge p x)) = gauge p x := by
  simpa only [StripLift.decode,StripLift.read,Strip.basis.apply_symm_apply,
    StripGraph.input] using StripLift.decode_read hu x

theorem reflected_twice (hu : 0 < p.u 0) (x : V) :
    quotient p (quotient p (slice p.u x)) =
      slice p.u ((reflect ∘ q p) ((reflect ∘ q p) x)) := by
  have h (v : V) : quotient p (slice p.u v) = slice p.u (q p v) :=
    (project_gauge hu (F p (slice p.u v))).symm
  simp only [Function.comp_apply,BranchChart.equivariant,Strip.involution,h]

theorem phase_trap (hu : 0 < p.u 0) (hc : Exchanged p (slice p.u y))
    (he : P e = 1) (hd : HasFDerivAt (reflect ∘ q p) L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∃ U δ K r, Trap p (slice p.u y) U δ K r ∧
      ∀ᶠ x in 𝓝 (slice p.u y), gauge p x ∈ U := by
  let f := reflect ∘ q p
  obtain ⟨b,hb,hb',hb₁⟩ := size_contract he (exchange_fixed hu hc) hd hl hk hk' hv
  have hs : DifferentiableAt ℝ (slice p.u) y :=
    (smooth_slice p.u).differentiable (by simp) y
  let M := ‖fderiv ℝ (slice p.u) y‖+1
  have hm : ‖fderiv ℝ (slice p.u) y‖ < M := lt_add_one _
  let D := 1+‖e‖
  have hm' : 0 < M := by unfold M; positivity
  have hd' : 0 < D := by unfold D; positivity
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp
    ((hs.continuousAt.eventually (StripLift.valid hc)).and
      ((StripLift.control hs.hasFDerivAt hm).and hb₁))
  let B : Set V := {v | D*size P e (v-y) < a}
  have hmem : B ∈ 𝓝 y := by
    have ht : Continuous (fun v => D*size P e (v-y)) := by unfold size; fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds (by simpa [size] using ha))
  have hdist (v : V) (hB : v ∈ B) : dist v y < a := by
    rw [dist_eq_norm]
    exact (norm_upper P e _).trans_lt hB
  have hstep (v : V) (hB : v ∈ B) : size P e (f v-y) ≤ b * size P e (v-y) :=
    (h (hdist v hB)).2.2
  have hstay (v : V) (hB : v ∈ B) : f v ∈ B := by
    have ht := (hstep v hB).trans (mul_le_of_le_one_left (size_nonneg _ _ _) hb'.le)
    exact (mul_le_mul_of_nonneg_left ht hd'.le).trans_lt hB
  let U := slice p.u '' B
  let δ := fun x => size P e (proj p.u x-y)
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
      exact (h (hdist v hv')).2.1.trans (mul_le_mul_of_nonneg_left (norm_upper P e _) hm'.le)
    · rintro _ ⟨v,hv',rfl⟩
      simp only [δ,reflected_twice hu,BranchChart.read_slice hu,mul_assoc]
      exact (hstep _ (hstay v hv')).trans (mul_le_mul_of_nonneg_left (hstep v hv') hb)
  · have ha' : anchor p (slice p.u y) ≠ 0 := by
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

theorem phase_lift (hu : 0 < p.u 0) (hc : Exchanged p (slice p.u y))
    (he : P e = 1) (hd : HasFDerivAt (reflect ∘ q p) L y)
    (hl : size P e (L e) < 1) (hk : 0 ≤ k) (hk' : k < 1)
    (hv : ∀ v, P v = 0 → size P e (L v) ≤ k * ‖v‖) :
    ∀ᶠ x in 𝓝 (slice p.u y), ∃ b : ℂ, ‖b‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p ∘ F p)^[n] x) atTop (𝓝 (rotate b (slice p.u y))) ∧
      Tendsto (fun n : ℕ => F p ((F p ∘ F p)^[n] x)) atTop (𝓝 (rotate b (F p (slice p.u y)))) := by
  obtain ⟨U,δ,K,r,ht,hm⟩ := phase_trap hu hc he hd hl hk hk' hv
  have ha : Continuous (anchor p) := by unfold anchor; fun_prop
  have hn : anchor p (slice p.u y) ≠ 0 := by
    obtain ⟨a,h₁,h₂⟩ := hc.slice
    rw [h₂]
    positivity
  filter_upwards [hm,ha.continuousAt.eventually_ne hn] with x hx h₀
  exact ht.limit (y:=fun n => (F p ∘ F p)^[n] x)
    (fun n => Function.iterate_succ_apply' _ _ _) h₀ hx

end TriOctagon.ABC
