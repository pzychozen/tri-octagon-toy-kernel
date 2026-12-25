module

public import TriOctagon.TorusMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The prescribed advancing drive, cyclic torque and clipped Euler increment. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Fading

def H (t : ℝ) := 2*Real.exp (-t/2)*Real.cos t + Real.exp (-3*t/10)*Real.sin t +
  3/2*Real.exp (-7*t/10) + Real.exp (-2*t/5)

def torque (p : Point) : Point :=
  (⟨p.1.im^2-p.1.re*p.2,p.2^2-p.1.re*p.1.im⟩,p.1.re^2-p.1.im*p.2)

def kick (α : ℝ) (p : Point) (n : ℕ) :=
  (α * H (n/10)) • torque p

def coefficient (q : Point) := min 1 ((4/5)/(length q + 1/100000))
def delta (α : ℝ) (p : Point) (n : ℕ) :=
  (coefficient (kick α p n)/10) • kick α p n

def advance (α : ℝ) (n : ℕ) (p : Point) := remap (p + delta α p n)
def envelope (α : ℝ) (n : ℕ) := 0.225*|α| * |H (n/10)|

theorem drive_bound {t : ℝ} (ht : 0 ≤ t) :
    |H t| ≤ 5.5*Real.exp (-3*t/10) := by
  let a := 2*Real.exp (-t/2)*Real.cos t
  let b := Real.exp (-3*t/10)*Real.sin t
  let c := 3/2*Real.exp (-7*t/10)
  let d := Real.exp (-2*t/5)
  have ha : |a| ≤ 2*Real.exp (-3*t/10) := by
    rw [show |a| = |2*Real.exp (-t/2)| * |Real.cos t| from abs_mul _ _,
      abs_of_pos (by positivity : 0 < 2*Real.exp (-t/2))]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one t)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hb : |b| ≤ Real.exp (-3*t/10) := by
    unfold b
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one t)
  have hc : |c| ≤ 3/2*Real.exp (-3*t/10) := by
    unfold c
    rw [abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  have hd : |d| ≤ Real.exp (-3*t/10) := by
    unfold d
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith)
  change |a+b+c+d| ≤ _
  linarith only [ha,hb,hc,hd,abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d]

theorem summable_envelope (α : ℝ) : Summable (envelope α) := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-3/100)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  apply Summable.of_nonneg_of_le (fun n => by unfold envelope; positivity) _
    (h.mul_left (0.225*|α| * 5.5))
  intro n
  rw [← Real.exp_natCast_mul,show (n:ℝ)*(-3/100) = -3*(n/10)/10 by ring,mul_assoc _ 5.5]
  exact mul_le_mul_of_nonneg_left (drive_bound (by positivity)) (by positivity)

theorem scale_length (r : ℝ) (p : Point) : length (r • p) = |r| * length p := by
  apply (sq_eq_sq₀ (show 0 ≤ length (r • p) from norm_nonneg _)
    (show 0 ≤ |r| * length p from mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [length_sq,mul_pow,sq_abs,length_sq]
  change (r*p.2)^2 + ‖r • p.1‖^2 = _
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem torque_le (p : Point) : length (torque p) ≤ length p ^ 2 := by
  have he : length (torque p)^2 = (length p^2)^2 -
      (p.1.re*p.2 + p.1.re*p.1.im + p.1.im*p.2)^2 := by
    simp only [length_sq,sq,torque]
    ring
  nlinarith [sq_nonneg (p.1.re*p.2 + p.1.re*p.1.im + p.1.im*p.2),sq_nonneg (length p)]

theorem delta_le (α : ℝ) (p : Point) (n : ℕ) :
    length (delta α p n) ≤ 0.08 ∧ length (delta α p n) ≤ length (kick α p n)/10 := by
  let q := kick α p n
  have hq : 0 ≤ length q := norm_nonneg _
  have hc : 0 ≤ coefficient q := by unfold coefficient; positivity
  have h₁ : coefficient q ≤ 1 := min_le_left _ _
  have h₂ : coefficient q * (length q + 1/100000) ≤ 4/5 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  change length ((coefficient q/10) • q) ≤ _ ∧ length ((coefficient q/10) • q) ≤ length q / 10
  rw [scale_length,abs_of_nonneg (by positivity)]
  constructor <;> nlinarith

theorem delta_fades (α : ℝ) {p : Point} (hp : On p) (n : ℕ) :
    length (delta α p n) ≤ envelope α n := by
  apply (delta_le α p n).2.trans
  have he : length (torque p) ≤ 9/4 :=
    (torque_le p).trans (by nlinarith [hp.2,show 0 ≤ length p from norm_nonneg _])
  rw [kick,scale_length,abs_mul,envelope]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ |α| * |H (n/10)| by positivity)]

end TriOctagon.Fading
