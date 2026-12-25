module

public import TriOctagon.ABCChart

/-! Regularity follows already from the equation and the positive real
parts of the three inputs. A vanished prestage site or gauge would force
a vanishing real part at output. No additional chart bounds are used. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Strip Alternating FlipArithmetic BranchChart
open scoped ComplexConjugate

variable {u : FlipArithmetic.U} {μ : ℝ} {f : ℝ → V}

theorem host_gt (hu : Host u) (i : Site) : 1 < u i := by
  refine lt_of_lt_of_le ?_ (((FlipJet.host_iff u).mp hu) i).1
  unfold FlipJet.lower StripCase.hostM2
  split_ifs <;> norm_num [Strip.T]

theorem real_bound {R : Field} (hf : Graph R f) (ht : μ ∈ positive) (j : I) :
    -1 < t μ (f μ) * unscale (f μ) j := by
  have hv := nu_bound hf (included ht)
  have hn := nu_pos hf (included ht)
  have hp : 0 < t μ (f μ) := div_pos ht.1 hn
  have hu : t μ (f μ) ≤ 1 := (div_le_one hn).mpr (by linarith only [hv,ht.2])
  have hz := (norm_le_pi_norm _ j).trans (graph_bounds hf (included ht)).2.2
  rw [Real.norm_eq_abs,abs_le] at hz
  have he : -1 < unscale (f μ) j := by
    fin_cases j <;> norm_num [unscale,units,weight] at * <;> linarith
  nlinarith only [hp,hu,he]

theorem positive_input (hu : Host u) (hf : Graph (residual u) f) (ht : μ ∈ positive)
    (i : Site) : 0 < (slice u (branch u f μ) i).re := by
  have hg := host_gt hu i
  have hx (j : I) : 0 < u i + t μ (f μ) * unscale (f μ) j := by
    linarith only [hg,real_bound hf ht j]
  simp only [slice]
  split_ifs
  · exact hx 0
  · exact hx 1
  · exact hx 2

theorem positive_outputs {p : Model} {z : V} (he : q p z = reflect z)
    (hr : ∀ i, 0 < (slice p.u z i).re) (i : Site) :
    0 < (quotient p (slice p.u z) i).re := by
  have h (j : I) (hj : j.val < 3) := (congrFun he j).trans
    (show reflect z j = z j by rw [reflect_coord,ite_eq_left hj])
  have h₀ : (quotient p (slice p.u z) 0).re - p.u 0 = z 0 := h 0 (by decide)
  have h₁ : (quotient p (slice p.u z) 1).re - p.u 1 = z 1 := h 1 (by decide)
  have h₂ : (quotient p (slice p.u z) 2).re - p.u 2 = z 2 := h 2 (by decide)
  have hi := hr i
  have h₃ : (2:Site) ≠ 0 := by decide
  have h₄ : (2:Site) ≠ 1 := by decide
  rcases (by decide : ∀ k : Site, k = 0 ∨ k = 1 ∨ k = 2) i with rfl|rfl|rfl <;>
    simp [slice,h₃,h₄] at hi <;> linarith

theorem live_of_outputs {p : Model} {x : Tri}
    (h : ∀ i, 0 < (quotient p x i).re) :
    regular p x ∧ anchor p (F p x) ≠ 0 := by
  constructor
  · intro i hi
    have he := h i
    simp [quotient,gauge,Symmetry.rotate,F,Native.step,Native.sync,Native.turn,hi] at he
  · intro hi
    have he := h 0
    simp [quotient,gauge,Symmetry.rotate,phase,hi] at he

theorem exchanged (hu : Host u) (hf : Graph (residual u) f) (ht : μ ∈ positive) :
    Exchanged (model u μ) (slice u (branch u f μ)) := by
  have hpos (i : Site) : 0 < (model u μ).u i := lt_trans zero_lt_one (host_gt hu i)
  have hx := positive_input hu hf ht
  have hp : Positive (model u μ) (slice u (branch u f μ)) := by
    refine ⟨(anchor (model u μ) (slice u (branch u f μ))).re,?_,Complex.ext rfl (StripCase.plane _ (hpos 0) _)⟩
    rw [anchor,Complex.re_sum]
    exact Finset.sum_pos (fun i _ => by simpa using mul_pos (hpos i) (hx i)) Finset.univ_nonempty
  obtain ⟨he,hs⟩ := ABC.oriented hu hf ht
  obtain ⟨hl,hg⟩ := live_of_outputs (positive_outputs he hx)
  refine BranchChart.exchange (hpos 0) hp hl hg he ?_
  by_contra! hz
  simp [projection,hz.1,hz.2] at hs

end TriOctagon.ABC
