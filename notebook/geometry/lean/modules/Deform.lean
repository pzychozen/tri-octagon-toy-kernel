import Signed

/-! A centered family whose two maximizing origins are the two square roots
of the deformation parameter. The spectral quantities below are evaluated
on the family of preparations before any update. -/
noncomputable section
namespace TriOctagon.VesicaDeform
open Readouts Magnetic Native309 VesicaOrigins
open scoped ComplexConjugate

def deform (w : ℂ) : Triad := fun j => input j - w^2/2 * (star (input j))

theorem even (w : ℂ) : deform (-w) = deform w := by
  funext j
  simp [deform]

theorem mean_zero (w : ℂ) : Graph.mean (deform w) = 0 := by
  have h := input_sum
  unfold Graph.total at h
  have c := congrArg (fun z : ℂ => conj z) h
  simp only [map_add,map_zero] at c
  unfold Graph.mean Graph.total deform
  simp only [Complex.star_def]
  linear_combination h/3 - w^2/6*c

theorem moment (w : ℂ) : bilinear (deform w) = -3*w^2 := by
  have h := (saturation input (by rw [silent.2.2]; norm_num)).mp entrance
  unfold bilinear at h
  have c := congrArg (fun z : ℂ => conj z) h
  simp only [map_add,map_zero,map_pow] at c
  have n (j : ZMod 3) : input j * conj (input j) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, input_unit]
    norm_num
  unfold bilinear deform
  simp only [Complex.star_def]
  linear_combination h + w^4/4*c - w^2*(n 0) - w^2*(n 1) - w^2*(n 2)

theorem discriminant (w : ℂ) : delta (deform w) = w^2 := by
  rw [delta, mean_zero, moment]
  ring

theorem channel (a z : ℂ) :
    Complex.normSq (z-a*conj z) =
    (1 + Complex.normSq a) * Complex.normSq z -
    2 * (a.re*(z^2).re + a.im*(z^2).im) := by
  simp [Complex.normSq_apply,sq]
  ring

theorem power_general (w : ℂ) :
    intensity (deform w) = 3 * (1 + Complex.normSq (w^2/2)) := by
  have h := (saturation input (by rw [silent.2.2]; norm_num)).mp entrance
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [bilinear,Complex.add_re,Complex.add_im,Complex.zero_re,Complex.zero_im] at hr hi
  have p := silent.2.2
  unfold intensity at p ⊢
  simp only [deform,Complex.star_def,channel]
  linear_combination (1 + Complex.normSq (w^2/2)) * p -
    2 * (w^2/2).re * hr - 2 * (w^2/2).im * hi

theorem area_scale (a x y : ℂ) :
    area (x-a*conj x) (y-a*conj y) = (1-Complex.normSq a)*area x y := by
  simp [area,Complex.normSq_apply]
  ring

theorem signed_general (w : ℂ) :
    gamma (deform w) = (1-Complex.normSq (w^2/2))*gamma input := by
  simp only [gamma,cA,cB,cC,deform,Complex.star_def,area_scale]
  ring

theorem noncollapsed (w : ℂ) : ¬ collapsed (deform w) := by
  intro h
  have a := mean_zero w
  unfold Graph.mean Graph.total at a
  rw [← h.1, ← h.2] at a
  have b : deform w 0 = 0 := by linear_combination a
  have p := power_general w
  unfold intensity at p
  rw [← h.1, ← h.2, b, map_zero] at p
  linarith only [p, Complex.normSq_nonneg (w^2/2)]

theorem optimal_iff (w o : ℂ) : optimal (deform w) o ↔ o^2 = w^2 := by
  rw [classify, and_iff_right (noncollapsed w), ← all_roots, complete, mean_zero,
    discriminant,sub_zero,mul_eq_zero,or_iff_right (by norm_num : (3:ℂ) ≠ 0),sub_eq_zero]

theorem quarter (w : ℂ) (hw : ‖w‖ = 1) : Complex.normSq (w^2/2) = 1/4 := by
  norm_num [Complex.normSq_eq_norm_sq,norm_div,norm_pow,hw]

theorem power (w : ℂ) (hw : ‖w‖ = 1) : intensity (deform w) = 15/4 := by
  rw [power_general,quarter w hw]
  norm_num

theorem signed_area (w : ℂ) (hw : ‖w‖ = 1) :
    gamma (deform w) = 3/4 * gamma input := by
  rw [signed_general,quarter w hw]
  ring

theorem nonzero (w : ℂ) (hw : ‖w‖ = 1) : gamma (deform w) ≠ 0 := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  have h : gamma input = -3 * Real.sqrt 3 / 2 := by
    norm_num [gamma,cA,cB,cC,area,input,hz,ho]
    ring
  rw [signed_area w hw,h]
  exact ne_of_lt (by have hs : 0 < Real.sqrt 3 := by positivity
                     linarith only [hs])

theorem score (w : ℂ) (hw : ‖w‖ = 1) : areaMean (deform w) = 3/100 := by
  have h := gram_bilinear (deform w)
  rw [power w hw,moment] at h
  norm_num [Complex.normSq_eq_norm_sq,norm_pow,norm_mul,hw] at h
  rw [areaMean,power w hw,div_eq_iff (by norm_num)]
  linarith only [h]

#print axioms optimal_iff
#print axioms nonzero
#print axioms score

end TriOctagon.VesicaDeform
