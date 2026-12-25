module

public import TriOctagon.ABCStateSweep
public import TriOctagon.ABCClose

/-! Midpoint values and derivatives along the parameter. The one-sided
derivative used on the first interval comes from the entire extension.
The equality at its left endpoint uses the actual M2 limiting equation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet FlipArithmetic Filter Topology BranchPatches

variable {i : ℕ} {u : U} {μ : ℝ}

theorem value_bound (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : i < 128) (hc : valueCheck i (record i) = true) :
    Holds (record i).mid (residual u (mid i) (center (record i))) := by
  simp only [valueCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨rows,safe⟩ := verified_step hu fx (Y := fun _ => unscale (center (record i)))
    (middle_sound 0 i) (point_sound 0 (record i)) hc.1
  have he := normalized hu fx (ABC.within hi (mid_mem i)).1
    (regular hi (center_mem (record i))) safe.self_of_nhds
  rw [← he]
  exact fun j => within_sound (rows j (valid_rows hc.1 j)).1 (hc.2 j)

def line (s : ℝ) : V := s • Pi.single 0 (1:ℝ)
theorem line_zero (s : ℝ) : line s 0 = s := by simp [line]
theorem line_slope (s : ℝ) : HasDerivAt line (Pi.single 0 1) s := by
  have h := (hasDerivAt_id' s).smul_const (Pi.single 0 1 : V)
  rw [one_smul] at h
  exact h

def param (u : U) (p : Record) (v : V) := display u (v 0) (center p)

theorem parameter_at (hu : Host u) (fx : FlipJet.Mu u u = u)
    (ht : μ ∈ interval i) (p : Record) (hc : valid (axis (slab i) 0) (point p) = true) :
    (∀ j, Enc (line μ) (run (axis (slab i) 0) (point p) j)
      (fun y => param u p y j)) ∧ Ready u μ (center p) := by
  have hv : Boxes.In (slab i) (line μ 0) := by rw [line_zero]; exact slab_sound ht
  obtain ⟨rows,safe⟩ := verified_step hu fx (Y := fun _ => unscale (center p))
    (variable_bound hv) (point_sound (line μ) p) hc
  refine ⟨rows,?_⟩
  have hg : Ready u (line μ 0) (center p) := safe.self_of_nhds
  rwa [line_zero] at hg

theorem parameter_bound (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : i < 128) (hc : slopeCheck i (record i) = true) (ht : μ ∈ interval i) :
    ∃ d, HasDerivWithinAt (fun t => residual u t (center (record i))) d (interval i) μ ∧
      Holds (record i).slope d := by
  simp only [slopeCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  let p := record i
  have rows := fun j => (parameter_at hu fx ht p hc.1).1 j (valid_rows hc.1 j)
  have hd : DifferentiableAt ℝ (param u p) (line μ) :=
    differentiableAt_pi.mpr fun j => (rows j).2.1
  have he (t : ℝ) (h : t ∈ interval i) :
      residual u t (center p) = (param u p ∘ line) t := by
    rw [Function.comp_apply,param,line_zero]
    exact (normalized hu fx (ABC.within hi h).1 (regular hi (center_mem p))
      (parameter_at hu fx h p hc.1).2).symm
  have h := hd.hasFDerivAt.comp_hasDerivAt μ (line_slope μ)
  refine ⟨_,h.hasDerivWithinAt.congr he (he μ ht),fun j => ?_⟩
  have hh := (rows j).2.2 0
  rw [fderiv_apply hd] at hh
  exact within_sound hh (hc.2 j)

theorem all_three (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hi : i < 128) (hc : verified i = true) : Estimates (residual u) i (record i) := by
  simp only [verified,Bool.and_eq_true] at hc
  exact ⟨value_bound hu fx hi hc.1.1,
    fun _ h => parameter_bound hu fx hi hc.1.2 h,
    fun _ h _ hz => matrix_bound hu fx hi hc.2 h hz⟩

end TriOctagon.ABC.Sweep
