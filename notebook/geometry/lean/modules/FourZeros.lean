import Threshold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Four zeros in the reflection-symmetric unit family.
The argument t is measured in turns. It is distinct from any horizontal mark. -/
noncomputable section
namespace TriOctagon.FourZeros
open Native Readouts Native309 Compare309 Threshold309 Real

def seed (t : ℝ) := face (cos (2*π*t)) (sin (2*π*t))

def residual (g l : ℝ) (w : Wells 3) (h t : ℝ) : ℝ :=
  Compare309.inner 309 10 31 / SRGFourMarks.outer 309 10 31 * areaMean (seed t) -
    response (1/20) g l w (seed t) h

theorem unit_seed (t : ℝ) : unitSites (seed t) :=
  face_unit (cos_sq_add_sin_sq _)

theorem square_seed (t : ℝ) :
    bilinear (seed t) = ((1+2*cos (2*(2*π*t)) : ℝ) : ℂ) := by
  rw [seed, face_square, cos_two_mul']

theorem defect (g l : ℝ) (w : Wells 3) (h t : ℝ) (hh : h ≠ 0) :
    residual g l w h t = -(1+2*cos (2*(2*π*t)))^2/1800 := by
  have hi := unit_intensity (unit_seed t)
  have eq := gram_bilinear (seed t)
  rw [hi,square_seed,Complex.normSq_eq_norm_sq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at eq
  rw [residual, all_edges _ _ _ _ _ _ (by rw [hi]; norm_num) hh, areaMean, hi]
  have ratio : Compare309.inner 309 10 31 / SRGFourMarks.outer 309 10 31 = 3/50 := by
    norm_num [Compare309.inner,SRGFourMarks.outer,SRGShared.position,SRGClosest.L]
  rw [ratio]
  linarith only [eq]

theorem equivalent (g l : ℝ) (w : Wells 3) (h t : ℝ) :
    residual g l w h t = 0 ↔ Fits 309 10 31 (1/20) g l w (seed t) h := by
  have ho := SRGFourMarks.outer_pos (k:=309) (by decide) 10 31
  rw [residual,sub_eq_zero,div_mul_eq_mul_div,div_eq_iff ho.ne',Fits,mul_comm _ (areaMean _)]

theorem angles (t : ℝ) (ht : 0 ≤ t) (hp : t < 1) :
    cos (2*(2*π*t)) = -(1/2) ↔
    t = 1/6 ∨ t = 1/3 ∨ t = 2/3 ∨ t = 5/6 := by
  have hv : cos (π - π/3) = -(1/2) := by rw [cos_pi_sub,cos_pi_div_three]
  rw [← hv,eq_comm,Real.cos_eq_cos_iff]
  constructor
  · rintro ⟨k,h|h⟩
    · have he : 4*t = 2*(k:ℝ)+2/3 := by
        apply mul_right_cancel₀ Real.pi_pos.ne'
        linarith only [h]
      have h₁ : (-1:ℝ) < k := by linarith
      have h₃ : (k:ℝ) < 2 := by linarith
      have h₄ : -1 < k := by exact_mod_cast h₁
      have h₅ : k < 2 := by exact_mod_cast h₃
      interval_cases k <;> norm_num at he
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · have he : 4*t = 2*(k:ℝ)-2/3 := by
        apply mul_right_cancel₀ Real.pi_pos.ne'
        linarith only [h]
      have h₁ : (0:ℝ) < k := by linarith
      have h₂ : (k:ℝ) < 3 := by linarith
      have h₃ : 0 < k := by exact_mod_cast h₁
      have h₄ : k < 3 := by exact_mod_cast h₂
      interval_cases k <;> norm_num at he
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,Or.inl (by push_cast; ring)⟩
    · exact ⟨1,Or.inr (by push_cast; ring)⟩
    · exact ⟨1,Or.inl (by push_cast; ring)⟩
    · exact ⟨2,Or.inr (by push_cast; ring)⟩

theorem four_zeros (g l : ℝ) (w : Wells 3) (h t : ℝ) (hh : h ≠ 0)
    (ht : 0 ≤ t) (hp : t < 1) :
    Fits 309 10 31 (1/20) g l w (seed t) h ↔
      t = 1/4-1/12 ∨ t = 1/4+1/12 ∨ t = 3/4-1/12 ∨ t = 3/4+1/12 := by
  rw [← equivalent, defect _ _ _ _ _ hh]
  have he : -(1+2*cos (2*(2*π*t)))^2/1800 = 0 ↔ cos (2*(2*π*t)) = -(1/2) := by
    rw [div_eq_zero_iff, neg_eq_zero, sq_eq_zero_iff]
    norm_num
    constructor <;> intro a <;> linarith
  rw [he,angles t ht hp]
  norm_num

end TriOctagon.FourZeros
