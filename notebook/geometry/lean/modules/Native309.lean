import TriOctagon.Magnetic
import TriOctagon.Alternating

/-! Local investigation of a normalized area and a transfer response.
The step, the Fourier input and the intensity are the existing kernel definitions. -/
noncomputable section
namespace TriOctagon.Native309
open Native Readouts Magnetic

def areaMean (x : Triad) : ℝ := chiralSq x / (3 * intensity x ^ 2)

theorem ceiling (x : Triad) (hx : 0 < intensity x) :
    areaMean x ≤ 1/12 := by
  rw [areaMean, div_le_iff₀ (by positivity)]
  linarith only [gram_bilinear x, Complex.normSq_nonneg (bilinear x)]

theorem saturation (x : Triad) (hx : 0 < intensity x) :
    areaMean x = 1/12 ↔ bilinear x = 0 := by
  rw [areaMean, div_eq_iff (by positivity), ← Complex.normSq_eq_zero]
  constructor <;> intro e <;> linarith only [e, gram_bilinear x]

theorem entrance : areaMean input = 1/12 := by
  rw [saturation _ (by rw [silent.2.2]; norm_num)]
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  apply Complex.ext <;> norm_num [bilinear, input, hz, ho, sq, Complex.mul_re, Complex.mul_im]
  · linear_combination -(Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))/2
  · ring

def shift (k d : Wells 3) (h : ℝ) : Wells 3 := fun i => k i + h * d i

def diff (e g l : ℝ) (k : Wells 3) (x : Triad) (d : Wells 3) (h : ℝ) :=
  intensity (step e g l (shift k d h) x) + intensity (step e g l (shift k d (-h)) x)
    - 2 * intensity (step e g l k x)

theorem affine (e g : ℝ) (k : Wells 3) (x : Triad) (d : Wells 3) (h : ℝ) (i : ZMod 3) :
    pre e g (shift k d h) x i = pre e g k x i + ((e*h*d i : ℝ) : ℂ)*x i := by
  unfold pre shift
  push_cast
  ring

theorem channel (e g l : ℝ) (k : Wells 3) (x : Triad) (d : Wells 3) (h : ℝ) (i : ZMod 3) :
    Complex.normSq (step e g l (shift k d h) x i) +
      Complex.normSq (step e g l (shift k d (-h)) x i) -
      2 * Complex.normSq (step e g l k x i) =
    2 * h^2 * e^2 * (d i)^2 * Complex.normSq (x i) := by
  simp only [Complex.normSq_eq_norm_sq, norm_step, affine]
  simp only [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem exact_diff (e g l : ℝ) (k : Wells 3) (x : Triad) (d : Wells 3) (h : ℝ) :
    diff e g l k x d h = 2 * h^2 * e^2 *
      ((d 0)^2 * Complex.normSq (x 0) + (d 1)^2 * Complex.normSq (x 1) +
       (d 2)^2 * Complex.normSq (x 2)) := by
  unfold diff intensity
  linear_combination channel e g l k x d h 0 + channel e g l k x d h 1 + channel e g l k x d h 2

def edge (a b : ZMod 3) : Wells 3 := fun i =>
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

def coefficient (e g l : ℝ) (k : Wells 3) (x : Triad) (d : Wells 3) (h : ℝ) :=
  diff e g l k x d h / (2 * h^2)

theorem one_edge (e g l : ℝ) (k : Wells 3) (h : ℝ) (hh : h ≠ 0) :
    coefficient e g l k input (edge 0 1) h = 2 * e^2 := by
  rw [coefficient, exact_diff, div_eq_iff (by positivity)]
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [edge, Complex.normSq_eq_norm_sq, input_unit, hz, ho]
  ring

def response (e g l : ℝ) (k : Wells 3) (x : Triad) (h : ℝ) :=
  (coefficient e g l k x (edge 0 1) h + coefficient e g l k x (edge 1 2) h +
    coefficient e g l k x (edge 2 0) h) / intensity x

theorem all_edges (e g l : ℝ) (k : Wells 3) (x : Triad) (h : ℝ)
    (hx : 0 < intensity x) (hh : h ≠ 0) :
    response e g l k x h = 2 * e^2 := by
  rw [response, div_eq_iff hx.ne']
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  simp only [coefficient, exact_diff, ← add_div]
  rw [div_eq_iff (by positivity)]
  norm_num [edge, hz, ho, Ne.symm hz, Ne.symm ho, intensity]
  ring

theorem parameter_test (e g l : ℝ) (k : Wells 3) (x : Triad) (h : ℝ)
    (hx : 0 < intensity x) (hh : h ≠ 0) :
    response e g l k x h = 1/200 ↔ e = 1/20 ∨ e = -(1/20) := by
  rw [all_edges _ _ _ _ _ _ hx hh, ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> intro he <;> linarith only [he]

open Alternating in
theorem paper_response (u : Wells 3) (m μ : ℝ) (x : Triad) (h : ℝ)
    (hx : 0 < intensity x) (hh : h ≠ 0) :
    let p := paper u m μ
    response p.ε p.g p.l p.k x h = 1/200 := by
  exact (parameter_test _ _ _ _ _ _ hx hh).mpr (Or.inl rfl)

end TriOctagon.Native309
