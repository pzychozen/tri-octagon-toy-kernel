import Bridge

/-! Test of units. The amplitude and the wells can be rescaled together.
One must say how a unit transfer is measured when comparing two models. -/
noncomputable section
namespace TriOctagon.Calibration309
open Native Readouts Native309 Compare309

def resize (c : ℝ) (x : Triad) : Triad := fun i => (c : ℂ) * x i
def wells (c : ℝ) (k : Wells 3) : Wells 3 := fun i => c^2 * k i

theorem pre_units (e g : ℝ) (k : Wells 3) (x : Triad) {c : ℝ} (hc : 0 < c) :
    pre (e/c^2) g (wells c k) (resize c x) = resize c (pre e g k x) := by
  funext i
  simp only [pre, wells, resize, lap, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc]
  push_cast
  have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp

theorem step_units (e g l : ℝ) (k : Wells 3) (x : Triad) {c : ℝ} (hc : 0 < c) :
    step (e/c^2) g l (wells c k) (resize c x) = resize c (step e g l k x) := by
  rw [step, pre_units _ _ _ _ hc, step]
  funext i
  simp only [sync, turn, resize, kick, pair, Complex.arg_ofReal_mul hc, mul_assoc]

theorem orbit_units (e g l : ℝ) (k : Wells 3) (x : Triad) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    (step (e/c^2) g l (wells c k))^[n] (resize c x) = resize c ((step e g l k)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,step_units _ _ _ _ _ hc]

theorem intensity_units (c : ℝ) (x : Triad) :
    intensity (resize c x) = c^2 * intensity x := by
  simp only [intensity, resize, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem area_units (x : Triad) {c : ℝ} (hc : 0 < c) (hx : 0 < intensity x) :
    areaMean (resize c x) = areaMean x := by
  rw [areaMean,areaMean,intensity_units]
  simp only [chiralSq, cA, cB, cC, resize, area_scale, Complex.normSq_ofReal]
  field_simp

theorem raw_units (e g l : ℝ) (k : Wells 3) (x : Triad) {c h : ℝ}
    (hc : 0 < c) (hx : 0 < intensity x) (hh : h ≠ 0) :
    response (e/c^2) g l (wells c k) (resize c x) h =
      response e g l k x h / c^4 := by
  have hp : 0 < intensity (resize c x) := by rw [intensity_units]; positivity
  rw [all_edges _ _ _ _ _ _ hp hh, all_edges _ _ _ _ _ _ hx hh]
  field_simp

/-- h is now measured in units of mean input intensity. -/
def relative (e g l : ℝ) (k : Wells 3) (x : Triad) (h : ℝ) :=
  (intensity x / 3)^2 * response e g l k x (h * (intensity x / 3))

theorem relative_law (e g l : ℝ) (k : Wells 3) (x : Triad) {h : ℝ}
    (hx : 0 < intensity x) (hh : h ≠ 0) :
    relative e g l k x h = 2 * (e * (intensity x / 3))^2 := by
  rw [relative,all_edges _ _ _ _ _ _ hx (by positivity)]
  ring

theorem relative_units (e g l : ℝ) (k : Wells 3) (x : Triad) {c h : ℝ}
    (hc : 0 < c) (hx : 0 < intensity x) (hh : h ≠ 0) :
    relative (e/c^2) g l (wells c k) (resize c x) h = relative e g l k x h := by
  have hp : 0 < intensity (resize c x) := by rw [intensity_units]; positivity
  rw [relative_law _ _ _ _ _ hp hh,relative_law _ _ _ _ _ hx hh,intensity_units]
  field_simp

theorem intrinsic_entrance (g l : ℝ) (k : Wells 3) {c h : ℝ} (hc : 0 < c) (hh : h ≠ 0) :
    areaMean (resize c Magnetic.input) = 1/12 ∧
    relative ((1/20)/c^2) g l (wells c k) (resize c Magnetic.input) h = 1/200 := by
  have hi : 0 < intensity Magnetic.input := by rw [Magnetic.silent.2.2]; norm_num
  rw [area_units _ hc hi, entrance, relative_units _ _ _ _ _ hc hi hh,
      relative_law _ _ _ _ _ hi hh, Magnetic.silent.2.2]
  norm_num

end TriOctagon.Calibration309
