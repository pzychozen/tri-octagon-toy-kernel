import Deform
import Axis

/-! Each noncentral segment reading is realized on a complete deformation
circle. The scalar comparison is made on the prepared states. -/
noncomputable section
namespace TriOctagon.VesicaRadius
open Readouts Magnetic Native Native309 VesicaDeform

def s (t : ℝ) := Real.sqrt (1+t^2/2)
def radius (t : ℝ) := t/(1+s t)

theorem root_pos (t : ℝ) : 0 < s t := by unfold s; positivity

theorem root_sq (t : ℝ) : (s t)^2 = 1+t^2/2 := by
  rw [s,Real.sq_sqrt (by positivity)]

theorem radius_pos {t : ℝ} (ht : 0 < t) : 0 < radius t := by
  have := root_pos t
  unfold radius
  positivity

theorem radius_small {t : ℝ} (ht : t ≤ 1) : radius t < 1 := by
  have h := root_pos t
  rw [radius, div_lt_iff₀ (by positivity)]
  linarith only [ht,h]

theorem amplitude (t : ℝ) : radius t ^ 2 / 2 = (s t - 1)/(s t + 1) := by
  have := root_pos t
  rw [radius,add_comm 1 (s t)]
  field_simp
  nlinarith only [root_sq t]

theorem general (w : ℂ) :
    areaMean (deform w) =
      ((1 - Complex.normSq (w^2/2))/(1 + Complex.normSq (w^2/2)))^2 / 12 := by
  have g := gram_bilinear (deform w)
  have j : Complex.normSq (-3*w^2) = 36*Complex.normSq (w^2/2) := by
    rw [show -3*w^2 = -6*(w^2/2) by ring, map_mul]
    norm_num
  rw [power_general, moment, j] at g
  have b : chiralSq (deform w) = 9/4 * (1-Complex.normSq (w^2/2))^2 := by
    linarith only [g]
  have hp := Complex.normSq_nonneg (w^2/2)
  rw [areaMean, power_general, b]
  field_simp
  ring

theorem term {w : ℂ} {t : ℝ} (hw : ‖w‖ = radius t) :
    Complex.normSq (w^2/2) = ((s t - 1)/(s t + 1))^2 := by
  rw [Complex.normSq_eq_norm_sq, norm_div,norm_pow,hw]
  norm_num [amplitude]

theorem rational (u : ℝ) (hu : 0 < u) :
    (1-((u-1)/(u+1))^2)/(1+((u-1)/(u+1))^2) = 2*u/(1+u^2) := by
  field_simp
  ring

theorem match_score {w : ℂ} {t : ℝ} (hw : ‖w‖ = radius t) :
    areaMean (deform w) = VesicaAxis.score t := by
  rw [general,term hw, rational _ (root_pos t),div_pow,mul_pow,root_sq]
  unfold VesicaAxis.score
  field_simp
  ring

theorem match_ratio {w : ℂ} {t : ℝ} (hw : ‖w‖ = radius t)
    (g l : ℝ) (a : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    response (1/20) g l a (deform w) h / areaMean (deform w) =
      VesicaAxis.ratio t := by
  have hn := Complex.normSq_nonneg (w^2/2)
  have hi : 0 < intensity (deform w) := by rw [power_general]; positivity
  rw [all_edges _ _ _ _ _ _ hi hh, match_score hw]
  unfold VesicaAxis.score VesicaAxis.ratio
  field_simp
  ring

theorem signed_nonzero {w : ℂ} {t : ℝ} (hw : ‖w‖ = radius t) (ht : t ≤ 1) :
    gamma (deform w) ≠ 0 := by
  have h : gamma input ≠ 0 := by
    intro he
    apply nonzero 1 (by simp)
    rw [signed_area 1 (by simp),he,mul_zero]
  rw [signed_general]
  apply mul_ne_zero _ h
  have hw1 : ‖w‖ < 1 := hw.trans_lt (radius_small ht)
  have hp := norm_nonneg w
  norm_num [Complex.normSq_eq_norm_sq, norm_div,norm_pow]
  have e : ‖w‖^2/2 < 1 := by nlinarith
  nlinarith [sq_nonneg ‖w‖]

#print axioms match_ratio
#print axioms signed_nonzero

end TriOctagon.VesicaRadius
