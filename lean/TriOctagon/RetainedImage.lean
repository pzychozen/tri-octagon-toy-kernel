module

public import TriOctagon.NPC
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! The exact joint arcsine condition for the NPC image. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Bearings
open scoped Real ComplexConjugate

def ratio (y : Data) (i : Site) :=
  areaAt y i / (Real.sqrt (y.1 0) * Real.sqrt (y.1 i))
def angle (y : Data) (i : Site) := Real.arcsin (ratio y i)
def spanOK (y : Data) : Prop :=
  (∀ i, y.1 i ∈ Set.Icc (81/100 : ℝ) (121/100)) ∧
  (∀ i, ratio y i ∈ Set.Icc (-1 : ℝ) 1) ∧
  ∃ a : ℝ, ∀ i, angle y i ∈ Set.Icc a (a+π/12)

private theorem ratio_eq {x : Tri} (hx : Admitted x) {u v : ℝ} {i : Site}
    (h0 : Lifted (x 0) u) (hi : Lifted (x i) v) :
    ratio (keep x) i = Real.sin (v-u) := by
  rw [ratio,keep_area,lifted_product h0 hi,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,(rotor_coord _).2]
  change _ / (Real.sqrt (‖x 0‖^2) * Real.sqrt (‖x i‖^2)) = _
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact mul_div_cancel_left₀ _ (mul_ne_zero (norm_ne_zero_iff.mpr (admitted_ne hx 0))
    (norm_ne_zero_iff.mpr (admitted_ne hx i)))

theorem joint_span (y : Data) : y ∈ retained ↔ spanOK y := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    change Admitted x at hx
    obtain ⟨a,ha⟩ := admitted_arc hx
    obtain ⟨u,⟨hu₁,hu₂⟩,hu⟩ := ha 0
    refine ⟨?_,?_,a-u,?_⟩
    · intro i
      obtain ⟨hl,hh⟩ := amplitude hx i
      change ‖x i‖^2 ∈ Set.Icc _ _
      constructor <;> nlinarith
    · intro i
      obtain ⟨v,_,hv⟩ := ha i
      rw [ratio_eq hx hu hv]
      exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    · intro i
      obtain ⟨v,⟨hv₁,hv₂⟩,hv⟩ := ha i
      rw [angle,ratio_eq hx hu hv,Real.arcsin_sin (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])]
      constructor <;> linarith
  · rintro ⟨hs,hr,a,ha⟩
    let r : Site → ℝ := fun i => Real.sqrt (y.1 i)
    let z : Tri := fun i => (r i:ℂ)*rotor (angle y i)
    have hp (i : Site) : 0 < y.1 i := by linarith [(hs i).1]
    have hsq (i : Site) : r i ^2 = y.1 i := Real.sq_sqrt (hp i).le
    have hn (i : Site) : ‖z i‖ = r i := by
      unfold z r
      rw [norm_mul,rotor_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hz (i : Site) : Lifted (z i) (angle y i) := by unfold Lifted; rw [hn]
    have hd : Admitted z := by
      refine ⟨a,?_⟩
      change ∀ i : Site, 9/10 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 11/10 ∧
        ∃ θ ∈ Set.Icc a (a+π/12), Lifted (z i) θ
      intro i
      have he : 0 ≤ r i := Real.sqrt_nonneg _
      have hf := hsq i
      obtain ⟨hl,hh⟩ := hs i
      rw [hn]
      exact ⟨by nlinarith,by nlinarith,_,ha i,hz i⟩
    have ht (i : Site) : (keep z).1 i = y.1 i := by
      change ‖z i‖^2 = _
      rw [hn,hsq]
    have h0 : angle y 0 = 0 := by simp [angle,ratio,areaAt]
    have he (i : Site) : areaAt (keep z) i = areaAt y i := by
      have he := ratio_eq hd (hz 0) (hz i)
      rw [h0,sub_zero,angle,Real.sin_arcsin' (hr i)] at he
      rw [ratio,ht,ht,ratio] at he
      exact (div_left_inj₀ (mul_ne_zero (Real.sqrt_pos.2 (hp 0)).ne'
        (Real.sqrt_pos.2 (hp i)).ne')).mp he
    exact ⟨z,hd,Prod.ext (funext ht) (Prod.ext (he 1) (he 2))⟩

end TriOctagon.NPC
