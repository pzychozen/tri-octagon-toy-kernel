module

public import TriOctagon.ABCTransport
public import TriOctagon.ABCRoot

/-! Closed source boxes and coordinate conventions for the three passes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC.Sweep
open StripJet Boxes FlipArithmetic BranchPatches Metric

variable {z : V} {i : ℕ} {p : Record} {μ : ℝ}

theorem radius_sound (z : V) (i : I) : Enc z (radius i) (fun _ => units i) := by
  apply constant
  simpa only [Int.cast_ofNat,units] using
    (exactInt (weight i)).div (by decide : (0:ℤ)<10000)

theorem center_sound (p : Record) (i : I) : In (atCenter p.c i) (center p i) :=
  (exactInt (p.c i)).div (by decide +kernel : (0:ℤ)<denom)

theorem point_sound (z : V) (p : Record) (i : I) :
    Enc z (point p i) (fun _ => unscale (center p) i) :=
  (constant (center_sound p i)).mul (radius_sound z i)

theorem ball_sound (hz : z ∈ domain p) (j : I) : Enc z (ball p j) (fun w => unscale w j) := by
  refine (variable_bound ?_).mul (radius_sound z j)
  have h : ‖z-center p‖ ≤ 1 := by rw [← dist_eq_norm]; exact hz
  have hl := (norm_le_pi_norm _ j).trans h
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hl
  have hw : In ⟨-S,S⟩ (z j-center p j) := by
    simp only [In,Int.cast_neg]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right hl.1 Boxes.positive.le,
      mul_le_mul_of_nonneg_right hl.2 Boxes.positive.le]
  simpa only [around,add_sub_cancel] using (center_sound p j).add hw

theorem middle_sound (z : V) (i : ℕ) : Enc z (middle i) (fun _ => mid i) := by
  apply constant
  have he := (exactInt (2*(i:ℤ)+1)).div (by decide : (0:ℤ)<51200)
  push_cast at he
  rw [mid,node,node,Nat.cast_add,Nat.cast_one]
  convert he using 1
  ring

theorem slab_sound (ht : μ ∈ interval i) : In (slab i) μ := by
  apply rounded (by decide : (0:ℤ)<25600)
  · change (((i:ℤ)*S:ℤ):ℝ) ≤ _
    push_cast
    have he := (div_le_iff₀ (by norm_num : (0:ℝ)<25600)).mp ht.1
    linarith only [mul_le_mul_of_nonneg_right he Boxes.positive.le]
  · change _ ≤ ((((i:ℤ)+1)*S:ℤ):ℝ)
    push_cast
    have he := (le_div_iff₀ (by norm_num : (0:ℝ)<25600)).mp ht.2
    push_cast at he
    linarith only [mul_le_mul_of_nonneg_right he Boxes.positive.le]

theorem within_sound {b : Box} {c : Strip.Cell} {r : ℝ} (hr : In b r)
    (hc : within b c = true) : Strip.In c (r*scale) := by
  simp only [within,decide_eq_true_eq] at hc
  have h₁ : (c.1:ℝ)*S ≤ b.lo*(scale:ℝ) := by exact_mod_cast hc.1
  have h₂ : (b.hi:ℝ)*scale ≤ c.2*(S:ℝ) := by exact_mod_cast hc.2
  have e : (0:ℝ) ≤ scale := by norm_num [scale]
  constructor <;> apply (mul_le_mul_iff_left₀ Boxes.positive).mp <;>
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr.1 e,mul_le_mul_of_nonneg_right hr.2 e]

theorem regular (hi : i < 128) (hz : z ∈ domain (record i)) : 0 < ν z := by
  have hh := (raw_bounds hi hz).1
  norm_num [ν,unscale,units,weight]
  linarith

end TriOctagon.ABC.Sweep
