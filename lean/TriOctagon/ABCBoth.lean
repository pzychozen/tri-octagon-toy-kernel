module

public import TriOctagon.ABCMetricRate
public import TriOctagon.ABCCompleted

/-! Stability of the original quotient along the connected branch.
The dynamical rate concerns the derivative at each root. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Alternating Filter Topology
open BranchChart (q equivariant)
open Strip (V reflect)

variable {u : U} {μ : ℝ} {z : V} {x : Tri} {g : ℝ → V}

theorem phase_successor (he : Exchanged (model u μ) x)
    (ha : Attracting (model u μ) x) :
    Attracting (model u μ) (F (model u μ) x) := by
  let f := F (model u μ)
  have hc : ContinuousAt f (f x) := by
    apply continuousAt_pi.mpr
    intro i
    exact (F_smooth (s:=fun _ => μ) (x:=id) contDiffAt_const contDiffAt_id
      he.other_regular i).continuousAt
  have hp : f (f x) = x := he.primitive.1
  have h : Tendsto f (𝓝 (f x)) (𝓝 x) := by
    have ht := hc.tendsto
    rw [hp] at ht
    exact ht
  filter_upwards [h.eventually ha] with y hy
  obtain ⟨b,hb,h₁,h₂⟩ := hy
  have e (n : ℕ) : (f ∘ f)^[n] (f y) = f ((f ∘ f)^[n] y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  refine ⟨b,hb,(tendsto_add_atTop_iff_nat 1).mp ?_,?_⟩
  · refine h₂.congr' (Eventually.of_forall fun n => ?_)
    change f ((f ∘ f)^[n] (f y)) = (f ∘ f)^[n+1] y
    rw [e,Function.iterate_succ_apply']; rfl
  · rw [he.primitive.1]
    exact h₁.congr' (Eventually.of_forall e)

def Rate (u : U) (μ : ℝ) (z : V) :=
  ∃ (L : V →L[ℝ] V) (E : V ≃L[ℝ] V), HasFDerivAt (H u μ) L z ∧
      ∀ v, ‖E.symm (L (E v))‖ ≤ (1-μ/20)*‖v‖

theorem graph_rate (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hg : Graph (residual u) g) (hm : μ ∈ positive) :
    Rate u μ (branch u g μ) := by
  have he := exchanged hu hg hm
  have hs := q_smooth (s:=fun _ => μ) (z:=id) contDiffAt_const contDiffAt_id he
  have hf : DifferentiableAt ℝ (H u μ) (branch u g μ) :=
    reflect.differentiableAt.comp _ (hs.differentiableAt (by simp))
  obtain ⟨l,hl,ht⟩ := covered (included hm)
  obtain ⟨hx,hz⟩ := hg.2 l hl μ ht
  obtain ⟨d,hd,hh⟩ := (raw_bounds_verified hu fx l hl).state μ ht _ hx
  obtain ⟨E,hE⟩ := MetricTest.rate hu fx hl ht hm hx hz hd hh hf.hasFDerivAt
  exact ⟨_,E,hf.hasFDerivAt,hE⟩

theorem Rate.square (h : Rate u μ z) (hm : μ ∈ positive)
    (hf : q (model u μ) z = reflect z) :
    let f := q (model u μ)
    ∃ (L : V →L[ℝ] V) (E : V ≃L[ℝ] V), HasFDerivAt (f ∘ f) L z ∧
      ∀ v, ‖E.symm (L (E v))‖ ≤ (1-μ/20)^2*‖v‖ := by
  obtain ⟨L,E,hd,hb⟩ := h
  have hn : H u μ z = z := by rw [H,hf,Strip.involution]
  have he : q (model u μ) ∘ q (model u μ) = H u μ ∘ H u μ := by
    funext w
    simp only [Function.comp_apply,H,equivariant,Strip.involution]
  dsimp only
  rw [he]
  refine ⟨L.comp L,E,(show HasFDerivAt (H u μ) L (H u μ z) by rwa [hn]).comp z hd,?_⟩
  intro v
  have ht := hb (E.symm (L (E v)))
  rw [E.apply_symm_apply] at ht
  rw [sq,mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left (hb v) (by linarith [hm.2]))

end TriOctagon.ABC
