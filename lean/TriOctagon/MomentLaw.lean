module

public import TriOctagon.Magnetic

/-!
# Conditional GM01 moment and mass correspondence

All consequences use the proposed dictionary. A proper pose is covered
because the proofs need only linearity and preservation of the real dot product.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.MomentLaw
open Stores Magnetic Readouts

abbrev Pose := V →ₗ[ℝ] V
def Orthogonal (R : Pose) := ∀ x y, dot (R x) (R y) = dot x y
def mass (m₀ α : ℝ) (x : Triad) := m₀ + α*intensity x
def moment (R : Pose) (κ : ℝ) (x : Triad) : V := κ • R (axial x)
def magnitude (v : V) : ℝ := Real.sqrt (dot v v)
def dipole (C r : ℝ) (n u v : V) := C/r^3 * (dot u v - 3*dot n u * dot n v)

theorem moment_sq {R : Pose} (hR : Orthogonal R) (κ : ℝ) (x : Triad) :
    dot (moment R κ x) (moment R κ x) = κ^2 * axialSq x := by
  rw [← dot_axial, ← hR (axial x) (axial x)]
  simp only [dot, moment, Pi.smul_apply, smul_eq_mul]
  ring

theorem refinement {R : Pose} (hR : Orthogonal R) (κ : ℝ) (x : Triad) :
    dot (moment R κ x) (moment R κ x) =
      κ^2 * (3/8 * (intensity x ^ 2 - Complex.normSq (bilinear x)) - gamma x ^ 2/2) := by
  rw [moment_sq hR]
  congr 1
  linarith [intensity_split x]

theorem magnitude_eq {R : Pose} (hR : Orthogonal R) (κ : ℝ) (x : Triad) :
    magnitude (moment R κ x) = |κ| * Real.sqrt (axialSq x) := by
  rw [magnitude,moment_sq hR, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

theorem plane {R : Pose} (hR : Orthogonal R) (κ : ℝ) (x : Triad) :
    dot (moment R κ x) (R zAxis) = 0 := by
  have h : dot (R (axial x)) (R zAxis) = 0 := by
    rw [hR]
    norm_num [dot,axial,zAxis]
  rw [← mul_zero κ, ← h]
  simp only [dot,moment,Pi.smul_apply,smul_eq_mul]
  ring

theorem envelope {R : Pose} (hR : Orthogonal R) (κ m₀ : ℝ) {α : ℝ} (hα : 0 < α) (x : Triad) :
    magnitude (moment R κ x) ≤ |κ|/α * Real.sqrt (3/8) * (mass m₀ α x - m₀) := by
  have hi : 0 ≤ intensity x := by
    unfold intensity
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  have h := Real.sqrt_le_sqrt (axial_bound x)
  rw [show 3*intensity x^2/8 = 3/8 * intensity x^2 by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/8), Real.sqrt_sq hi] at h
  rw [magnitude_eq hR, mass]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg κ)).trans_eq (by field_simp; ring)

theorem attained {R : Pose} (hR : Orthogonal R) (κ m₀ : ℝ) {α : ℝ} (hα : 0 < α) :
    magnitude (moment R κ sharpExample) = |κ|/α * Real.sqrt (3/8) *
      (mass m₀ α sharpExample - m₀) := by
  rw [magnitude_eq hR, mass, sharp_example.1, sharp_example.2,
    show (6:ℝ) = 3/8 * (4:ℝ)^2 by norm_num,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/8),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  field_simp
  ring

theorem preparation (R : Pose) (κ m₀ α : ℝ) (x : Triad) :
    mass m₀ α (mirror x) = mass m₀ α x ∧ moment R κ (mirror x) = -moment R κ x := by
  have h : axial (mirror x) = -axial x := by
    funext i
    simp only [axial, Pi.neg_apply,(mirror_signed x).1, (mirror_signed x).2.1]
    split_ifs <;> simp
  simp only [mass,(mirror_squared x).2.2.1,moment,h,map_neg,smul_neg,and_self]

theorem reverse (n u v : V) (C r : ℝ) :
    dipole C r n (-u) v = -dipole C r n u v ∧
    dipole C r n (-u) (-v) = dipole C r n u v := by
  simp only [dipole,dot,Pi.neg_apply]
  constructor <;> ring

/-- The two normalized nonconstant Fourier vectors, multiplied by an arbitrary amplitude. -/
def pure (c : ℂ) (x : Triad) : Triad := fun i => (c / Real.sqrt 3) * x i

private theorem scale (c : ℂ) : Complex.normSq (c / Real.sqrt 3) = ‖c‖^2 / 3 := by
  rw [Complex.normSq_eq_norm_sq,norm_div,div_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem equal_areas (c : ℂ) :
    let e := Real.sqrt 3 * ‖c‖^2 / 6
    let x := pure c input
    let y := pure c (mirror input)
    cA x = -e ∧ cB x = -e ∧ cC x = -e ∧ cA y = e ∧ cB y = e ∧ cC y = e := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  simp only [cA,cB,cC,pure,area_scale,scale,mirror,area_conj]
  norm_num [input,hz,ho,area]
  repeat' first | constructor | ring

theorem blind (R : Pose) (κ : ℝ) {c : ℂ} (hc : c ≠ 0) :
    let x := pure c input
    let y := pure c (mirror input)
    moment R κ x = 0 ∧ moment R κ y = 0 ∧ gamma x < 0 ∧ 0 < gamma y := by
  obtain ⟨a,b,d,e,f,g⟩ := equal_areas c
  have h (x : Triad) (hh : cA x = cB x) (hk : cB x = cC x) : moment R κ x = 0 := by
    have hz : axial x = 0 := by
      funext i
      simp only [axial,wx,wy,hh,hk,Pi.zero_apply]
      split_ifs <;> ring
    rw [moment,hz,map_zero,smul_zero]
  have hp : 0 < Real.sqrt 3 * ‖c‖^2 / 6 := by positivity
  refine ⟨h _ (a.trans b.symm) (b.trans d.symm), h _ (e.trans f.symm) (f.trans g.symm), ?_, ?_⟩
    <;> unfold gamma <;> linarith

end TriOctagon.MomentLaw
