module

public import TriOctagon.ABCValidity
public import TriOctagon.ABCIdentityOnset
public import TriOctagon.ABCWindows

/-! Derivatives with respect to all five radius coordinates. The enclosure
is on the closed ball. At any point, including its boundary, the checked
nonzero guards give equality of germs, hence a full Fréchet derivative. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet FlipArithmetic Filter Topology BranchPatches

variable {i : ℕ} {u : U} {μ : ℝ} {z : V}

def display (u : U) (μ : ℝ) (x : V) := Eval.formula Real.sqrt tail (params u) μ (unscale x)
def Ready (u : U) (μ : ℝ) (x : V) := Identity.Safe Real.sqrt tail (params u) μ (unscale x)

theorem normalized (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hm : 0 ≤ μ) (hn : 0 < ν z) (hs : Ready u μ z) :
    display u μ z = residual u μ z := by
  rcases hm.eq_or_lt with he|hp
  · subst μ
    exact Identity.onset_formula hu fx hn
  · rw [residual,ite_eq_right hp.ne']
    exact Identity.exact_formula hu fx hp hn hs

theorem state_enc (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : i < 128) (ht : μ ∈ interval i) (hz : z ∈ domain (record i))
    (h : valid (fixed (slab i)) (ball (record i)) = true) (j : I) :
    Enc z (run (fixed (slab i)) (ball (record i)) j) (fun y => residual u μ y j) := by
  obtain ⟨rows,safe⟩ := verified_step hu fx (z := z) (Y := unscale)
    (constant (slab_sound ht)) (ball_sound hz) h
  have hc : Continuous ν := (continuous_apply 4).mul continuous_const
  apply (rows j).congr
  intro _
  filter_upwards [safe,hc.continuousAt.eventually (lt_mem_nhds (regular hi hz))] with y hy hn
  exact congrFun (normalized hu fx (ABC.within hi ht).1 hn hy).symm j

theorem matrix_bound (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : i < 128) (hc : matrixCheck i (record i) = true)
    (ht : μ ∈ interval i) (hz : z ∈ domain (record i)) :
    ∃ d, HasFDerivAt (residual u μ) (Strip.derivative d) z ∧
      Strip.Held (record i).J scale d := by
  simp only [matrixCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  have rows := fun j => state_enc hu fx hi ht hz hc.1 j (valid_rows hc.1 j)
  have hd : DifferentiableAt ℝ (residual u μ) z :=
    differentiableAt_pi.mpr fun j => (rows j).2.1
  let L := fderiv ℝ (residual u μ) z
  let d : Strip.M := fun j k => L (Pi.single k 1) j
  have he : Strip.derivative d = L := by
    ext x j
    have hx : ∑ k, x k • (Pi.single k 1 : V) = x := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change (Matrix.mulVec d x) j = L x j
    conv => rhs; rw [← hx]
    simp [Matrix.mulVec,dotProduct,d,map_sum,Finset.sum_apply,mul_comm]
  refine ⟨d,he.symm ▸ hd.hasFDerivAt,fun j k => ?_⟩
  have hh := (rows j).2.2 k
  rw [fderiv_apply hd] at hh
  exact within_sound hh (hc.2 j k)

end TriOctagon.ABC.Sweep
