module

public import TriOctagon.CaptureSlope

/-! Map the closed trap into a validated enclosure of its actual first
image, then enclose the derivative of the composed map on the trap. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CaptureBounds
open CaptureGrid CaptureSlope StripEndpoint Matrix
open Strip (V M Held derivative)
open StripGraph (Input Region)
open Boxes (In S)
open Alternating (Model)
open BranchChart (q)
open EntranceReceipt (centers weights scale)

abbrev ModelData (p : Model) := Input endpoint p target

variable {x : V} {p : Model} {w : Region}

theorem jacobian (h : Input w p x) (hw : valid w) :
    Bound (q p) (mat w) S x := by
  have hd : DifferentiableAt ℝ (q p) x := differentiableAt_pi.mpr
    fun i => (h.row i (hw.2 i)).2.1
  let L := fderiv ℝ (q p) x
  let d : M := fun i j => L (Pi.single j 1) i
  have he : derivative d = L := by
    ext v i
    have hv : ∑ j, v j • (Pi.single j 1 : V) = v := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    change (d *ᵥ v) i = L v i
    conv => rhs; rw [← hv]
    simp [Matrix.mulVec,dotProduct,d,map_sum,Finset.sum_apply,mul_comm]
  refine ⟨d,he.symm ▸ hd.hasFDerivAt,fun i j => ?_⟩
  have hh := (h.row i (hw.2 i)).2.2 j
  rw [fderiv_apply hd] at hh
  exact hh

theorem base_state (i : Fin 5) : In (base.X i) (center i) :=
  (Boxes.exactInt (centers i)).div (by decide +kernel : 0 < scale)

theorem trap_state (h : Closed x) (i : Fin 5) : In (trap.X i) (x i) := by
  apply Boxes.rounded (by decide +kernel : 0 < scale)
  · have hl := mul_le_mul_of_nonneg_right (h.bounds i).1 Boxes.positive.le
    simp only [Int.cast_mul,Int.cast_ofNat]
    linarith only [hl]
  · have hu := mul_le_mul_of_nonneg_right (h.bounds i).2 Boxes.positive.le
    simp only [Int.cast_mul,Int.cast_ofNat]
    linarith only [hu]

theorem base_input (h : ModelData p) : Input base p center :=
  ⟨h.u,h.k,h.l,h.ε,h.g,base_state,safe.1.1⟩

theorem trap_input (h : ModelData p) (hx : Closed x) : Input trap p x :=
  ⟨h.u,h.k,h.l,h.ε,h.g,trap_state hx,safe.2.1.1⟩

theorem base_image (h : ModelData p) (i : Fin 5) :
    In ((image base).X i) (q p center i) :=
  ((base_input h).row i (safe.1.2 i)).1

theorem center_twice (h : ModelData p) (i : Fin 5) :
    In (returned.X i) (q p (q p center) i) := by
  have hc : Input (image base) p (q p center) :=
    ⟨h.u,h.k,h.l,h.ε,h.g,base_image h,safe.2.2.1.1⟩
  exact (hc.row i (safe.2.2.1.2 i)).1

theorem on_trap (h : ModelData p) (z : V) (hz : Closed z) :
    Bound (q p) (mat trap) S z :=
  jacobian (trap_input h hz) safe.2.1

theorem shifted (h : ModelData p) (hx : Closed x) (i : Fin 5) :
    In (far.X i) (q p x i) := by
  have hd := along (on_trap h) Boxes.pos center_closed hx hx.near width_pos.le i
  have hh : (CaptureGrid.row (mat trap) i:ℝ) * width ≤ pad i := by
    rw [width,← mul_div_assoc,div_le_iff₀ (by have := sc; positivity)]
    exact_mod_cast first i
  have hz : In ⟨-pad i,pad i⟩ (q p x i - q p center i) := by
    have hv := (le_div_iff₀ Boxes.positive).mp hd
    rw [← abs_of_pos Boxes.positive,← abs_mul] at hv
    simp only [In,Int.cast_neg]
    exact abs_le.mp (hv.trans hh)
  have he := (base_image h i).add hz
  rw [add_sub_cancel] at he
  exact he

theorem on_far (h : ModelData p) (hx : Closed x) :
    Bound (q p) (mat far) S (q p x) :=
  jacobian ⟨h.u,h.k,h.l,h.ε,h.g,shifted h hx,safe.2.2.2.1⟩ safe.2.2.2

theorem on_both (h : ModelData p) (z : V) (hz : Closed z) :
    Bound (q p ∘ q p) CaptureGrid.twice (S*S) z := by
  obtain ⟨d₁,hd₁,h₁⟩ := on_trap h z hz
  obtain ⟨d₂,hd₂,h₂⟩ := on_far h hz
  have hc : (derivative d₂).comp (derivative d₁) = derivative (d₂*d₁) := by
    ext v i
    change (d₂ *ᵥ (d₁ *ᵥ v)) i = ((d₂*d₁) *ᵥ v) i
    rw [mulVec_mulVec]
  exact ⟨d₂*d₁,hc ▸ hd₂.comp z hd₁,Strip.combine h₂ h₁⟩

end TriOctagon.CaptureBounds
