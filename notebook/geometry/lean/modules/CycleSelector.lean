import CycleChord
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A continuous optimal observer actually exists on the separated region.
The principal complex power is taken only in the open right half-plane. -/
noncomputable section
namespace TriOctagon.CycleSelector
open CycleSign CycleChord Readouts VesicaOrigins

def ratio (x : Triad) := (x 0 - x 1) / edge x
def aux (x : Triad) := (2:ℂ)/9 * (ratio x ^ 2 + 1 - ratio x)
def pick (x : Triad) :=
  Graph.mean x + Complex.I * edge x * (aux x ^ (((2:ℕ):ℂ)⁻¹))

theorem positive {x : Triad} (h : Narrow x) : 0 < (aux x).re := by
  have e := long_edge h
  have hr : ‖ratio x‖ < 1/2 := by
    rw [ratio,norm_div,div_lt_iff₀ (norm_pos_iff.mpr e)]
    unfold Narrow at h
    linarith
  have hi := (Complex.abs_im_le_norm _).trans_lt hr
  norm_num [aux,sq,div_eq_mul_inv]
  nlinarith only [abs_lt.mp hi,sq_nonneg (2*(ratio x).re-1)]

theorem picks {x : Triad} (h : Narrow x) : optimal x (pick x) := by
  apply (two_origins _ (distinct h)).2 _ |>.mpr
  rw [← all_roots,complete,pick,add_sub_cancel_left,mul_pow,
      Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0),
      mul_pow,Complex.I_sq,delta_sides]
  have e := long_edge h
  rw [show x 0-x 2 = edge x from rfl]
  unfold aux ratio
  field_simp
  ring

theorem continuous_pick : ContinuousOn pick {x | Narrow x} := by
  have a (i : ZMod 3) : Continuous (fun x : Triad => x i) := continuous_apply _
  have he : Continuous edge := (a 0).sub (a 2)
  have hr : ContinuousOn ratio {x | Narrow x} :=
    ((a 0).sub (a 1)).continuousOn.div he.continuousOn (fun _ h => long_edge h)
  have hc : ContinuousOn aux {x | Narrow x} :=
    continuousOn_const.mul (((hr.pow 2).add continuousOn_const).sub hr)
  have hg : Continuous (fun x : Triad => Graph.mean x) := by
    unfold Graph.mean Graph.total
    exact (((a 0).add (a 1)).add (a 2)).div_const _
  exact hg.continuousOn.add ((continuousOn_const.mul he.continuousOn).mul
    (hc.cpow_const fun _ h => Or.inl (positive h)))

theorem realized {w : ℝ → Triad} (h : NoSwap w) :
    track w (pick ∘ w) ∧ pick (w 2) = pick (w 0) :=
  ⟨⟨continuous_pick.comp h.1 h.2.2.1,fun t ht => picks (h.2.2.1 t ht)⟩,
    congrArg pick h.2.1⟩

#print axioms realized
end TriOctagon.CycleSelector
