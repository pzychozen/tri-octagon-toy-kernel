module

public import TriOctagon.GlobalEnergy

/-! Mild dynamics on a complete real energy space. The group carries the free
transport and the perturbation accounts for both sides of each work term. -/
@[expose] public section
namespace TriOctagon.Mild
open EnergyFlow Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Free (S : ℝ → E ≃ₗᵢ[ℝ] E) : Prop where
  zero : ∀ x, S 0 x = x
  add : ∀ s t x, S s (S t x) = S (s+t) x
  joint : Continuous (fun p : ℝ × E => S p.1 p.2)

structure Port (B : E → E) : Prop where
  cont : Continuous B
  work : ∀ x, ⟪x,B x⟫ = 0
  bounds : ∀ r : ℝ, 0 < r → ∃ K L : ℝ≥0,
    LipschitzOnWith K B {x | ‖x‖ ≤ r} ∧ ∀ x, ‖x‖ ≤ r → ‖B x‖ ≤ L

variable {S : ℝ → E ≃ₗᵢ[ℝ] E} {B : E → E}
def frame (S : ℝ → E ≃ₗᵢ[ℝ] E) (B : E → E) (t : ℝ) (x : E) :=
  S (-t) (B (S t x))

theorem law (h : Free S) (b : Port B) : Law (frame S B) := by
  constructor
  · exact fun x => h.joint.comp (continuous_id.neg.prodMk
      (b.cont.comp (h.joint.comp (continuous_id.prodMk continuous_const))))
  · intro t x
    rw [frame,← (S t).inner_map_map,h.add,add_neg_cancel,h.zero,b.work]
  · intro r hr
    obtain ⟨K,L,hk,hl⟩ := b.bounds r hr
    refine ⟨K,L,fun t => ⟨?_,?_⟩⟩
    · apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      rw [frame,frame,(S (-t)).isometry.dist_eq]
      have hrx : ‖S t x‖ ≤ r := by rw [LinearIsometryEquiv.norm_map]; exact hx
      have hry : ‖S t y‖ ≤ r := by rw [LinearIsometryEquiv.norm_map]; exact hy
      simpa only [(S t).isometry.dist_eq] using hk.dist_le_mul (S t x) hrx (S t y) hry
    · intro x hx
      rw [frame,LinearIsometryEquiv.norm_map]
      exact hl _ (by simpa using hx)

def Trajectory (S : ℝ → E ≃ₗᵢ[ℝ] E) (B : E → E) (x : E) (v : ℝ → E) :=
  Continuous v ∧ ∀ t, v t = S t x + ∫ s in (0:ℝ)..t, S (t-s) (B (v s))

variable [CompleteSpace E]

theorem rewind (h : Free S) {x : E} {v : ℝ → E} (hv : Trajectory S B x v) (t : ℝ) :
    S (-t) (v t) = x + ∫ s in (0:ℝ)..t, S (-s) (B (v s)) := by
  conv_lhs => rw [hv.2 t,map_add,h.add,neg_add_cancel,h.zero]
  congr 1
  erw [← (S (-t)).toLinearIsometry.intervalIntegral_comp_comm]
  apply intervalIntegral.integral_congr
  intro s _
  change S (-t) (S (t-s) _) = _
  rw [h.add,show -t+(t-s) = -s by ring]

theorem derivative (h : Free S) (b : Port B) {x : E} {v : ℝ → E}
    (hv : Trajectory S B x v) (t : ℝ) :
    HasDerivAt (fun s => S (-s) (v s)) (frame S B t (S (-t) (v t))) t := by
  let f := fun s => S (-s) (B (v s))
  have hc : Continuous f := h.joint.comp (continuous_id.neg.prodMk (b.cont.comp hv.1))
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [frame,h.add,add_neg_cancel,h.zero]
  exact (hd.const_add x).congr_of_eventuallyEq (Eventually.of_forall (rewind h hv))

theorem existence (h : Free S) (b : Port B) (x : E) :
    ∃! v, Trajectory S B x v := by
  obtain ⟨u,⟨hu,hd,_⟩,_⟩ := global_solution (law h b) x
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hv : Continuous (fun t => S t (u t)) := h.joint.comp (continuous_id.prodMk hc)
  have hf : Continuous (fun t => frame S B t (u t)) :=
    h.joint.comp (continuous_id.neg.prodMk (b.cont.comp hv))
  refine ⟨fun t => S t (u t),⟨hv,fun t => ?_⟩,?_⟩
  · have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hf.intervalIntegrable 0 t)
    have he' : u t = x + ∫ s in (0:ℝ)..t, frame S B s (u s) := by rw [he,hu]; abel
    change S t (u t) = _
    conv_lhs => rw [he',map_add]
    congr 1
    erw [← (S t).toLinearIsometry.intervalIntegral_comp_comm]
    apply intervalIntegral.integral_congr
    intro s _
    exact h.add t (-s) _
  · intro v hw
    funext t
    have h0 : S (-0) (v 0) = x := by simpa using rewind h hw 0
    have he := uniqueness (law h b) (show 0 < |t|+1 by positivity)
      (u := fun s => S (-s) (v s)) (v := u) (fun s _ => derivative h b hw s)
      (fun s _ => hd s) (h0.trans hu.symm) (x := t)
      ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
    change S (-t) (v t) = u t at he
    rw [← he,h.add,add_neg_cancel,h.zero]

theorem conserved (h : Free S) (b : Port B) {x : E} {v : ℝ → E}
    (hv : Trajectory S B x v) (t : ℝ) : ‖v t‖ = ‖x‖ := by
  have e := energy (law h b).work (u := fun s => S (-s) (v s))
    (fun s _ => derivative h b hv s) (t := t) (T := |t|+1)
    ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have h0 : S (-0) (v 0) = x := by simpa using rewind h hv 0
  rw [h0,LinearIsometryEquiv.norm_map] at e
  exact e

end TriOctagon.Mild
