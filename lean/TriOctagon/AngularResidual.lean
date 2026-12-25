module

public import TriOctagon.Episode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angular error budget for CREDIT, CAP and RECEIVE

The absolute sine integral is 3 at the credit witness and 4 at the return.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.AngularResidual

open Set Real
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def area (t : ℝ) := if t ≤ π then 1 - cos t else 3 + cos t

theorem angle {v d : ℝ → E} {F B : ℝ → ℝ} {a t : ℝ}
    (ht : t ∈ Icc (0:ℝ) (2*π)) (ha : 0 ≤ a)
    (h₀ : v 0 = 0) (hv : ∀ s, HasDerivAt v (d s) s)
    (hF : ∀ s ∈ Icc 0 t, HasDerivAt F (B s) s)
    (hB : ∀ s ∈ Icc 0 t, 0 ≤ B s)
    (hw : ∀ s ∈ Icc 0 t, ⟪v s,d s⟫ ≤ ‖v s‖ * (B s + a*|sin s|)) :
    ‖v t‖ ≤ F t - F 0 + a*area t := by
  have first (r : ℝ) (hr : 0 ≤ r) (hp : r ≤ π) (h : r ≤ t) :
      ‖v r‖ ≤ F r - F 0 + a*(1-cos r) := by
    have he : Icc (0:ℝ) r ⊆ Icc 0 t := Icc_subset_Icc_right h
    have hd (s : ℝ) (hs : s ∈ Icc 0 r) :
        HasDerivAt (fun y => F y - a*cos y) (B s + a*|sin s|) s := by
      rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans hp))]
      convert (hF s (he hs)).sub ((hasDerivAt_cos s).const_mul a) using 1
      ring
    have hn (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ B s + a*|sin s| :=
      add_nonneg (hB s (he hs)) (mul_nonneg ha (abs_nonneg _))
    have hh := Episode.compare (F := fun y => F y - a*cos y)
      (B := fun s => B s + a*|sin s|) hr hv hd hn (fun s hs => hw s (he hs))
    rw [h₀,norm_zero,cos_zero] at hh
    linarith
  unfold area
  split_ifs with hp
  · exact first t ht.1 hp le_rfl
  have he : Icc π t ⊆ Icc 0 t := Icc_subset_Icc_left pi_pos.le
  have hd (s : ℝ) (hs : s ∈ Icc π t) :
      HasDerivAt (fun y => F y + a*cos y) (B s + a*|sin s|) s := by
    have hn : sin s ≤ 0 := by
      have hs' := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.1)
        (show s-π ≤ π by linarith [hs.2,ht.2])
      simpa using hs'
    rw [abs_of_nonpos hn]
    exact (hF s (he hs)).add ((hasDerivAt_cos s).const_mul a)
  have hn (s : ℝ) (hs : s ∈ Icc π t) : 0 ≤ B s + a*|sin s| :=
    add_nonneg (hB s (he hs)) (mul_nonneg ha (abs_nonneg _))
  have hh := Episode.compare (F := fun y => F y + a*cos y)
    (B := fun s => B s + a*|sin s|) (le_of_not_ge hp) hv hd hn (fun s hs => hw s (he hs))
  have hπ := first π pi_pos.le le_rfl (le_of_not_ge hp)
  rw [cos_pi] at hh hπ
  linarith

theorem quadratic {v d : ℝ → E} {a b t : ℝ}
    (ht : t ∈ Icc (0:ℝ) (2*π)) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : v 0 = 0) (hv : ∀ s, HasDerivAt v (d s) s)
    (hw : ∀ s ∈ Icc 0 t, ⟪v s,d s⟫ ≤ ‖v s‖ * (b*s^2 + a*|sin s|)) :
    ‖v t‖ ≤ b*t^3/3 + a*area t := by
  have hd (s : ℝ) : HasDerivAt (fun r => b*r^3/3) (b*s^2) s := by
    convert (((hasDerivAt_id' s).pow 3).const_mul b).div_const 3 using 1
    ring
  simpa using angle ht ha h₀ hv (fun s _ => hd s)
    (fun s _ => mul_nonneg hb (sq_nonneg s)) hw

theorem three : area (3*π/2) = 3 := by
  rw [area,ite_eq_right (by linarith [pi_pos] : ¬ 3*π/2 ≤ π),
    show 3*π/2 = π/2+π by ring,cos_add_pi,cos_pi_div_two,neg_zero,add_zero]

theorem full : area (2*π) = 4 := by
  rw [area,ite_eq_right (by linarith [pi_pos] : ¬ 2*π ≤ π),cos_two_pi]
  norm_num

structure Window (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b κ : ℝ) where
  v : ℝ → E
  d : ℝ → E
  ha : 0 ≤ a
  hb : 0 ≤ b
  hk : 0 < κ
  empty : v 0 = 0
  strong : ∀ s, HasDerivAt v (d s) s
  residual : ∀ s ∈ Icc 0 (2*π), ⟪v s,d s⟫ ≤ ‖v s‖ * (b/κ^2*s^2 + a/κ*|sin s|)

theorem budget {a b κ t : ℝ} (w : Window E a b κ) (ht : t ∈ Icc 0 (2*π)) :
    ‖w.v t‖ ≤ area t*a/κ + (b*t^3/3)/κ^2 := by
  have h := quadratic ht (div_nonneg w.ha w.hk.le) (div_nonneg w.hb (sq_nonneg κ))
    w.empty w.strong (fun s hs => w.residual s ⟨hs.1,hs.2.trans ht.2⟩)
  exact h.trans_eq (by ring)

end TriOctagon.AngularResidual
