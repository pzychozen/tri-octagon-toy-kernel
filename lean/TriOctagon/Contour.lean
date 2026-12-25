module

public import TriOctagon.ReceiverBound
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# GM06 C17. Signed samples on the receiving rim

F is the scalar projection onto the rotating tangent, after each frame
has been restored. A turn is closed. No point at 2π is counted twice.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Contour
open ReceiverBound Loops
open scoped Real Interval

def continuousReading (F : ℝ → ℝ) (b : ℝ) := (∫ θ in (0:ℝ)..2*π, F θ)/(π*b)
def sample (F : ℝ → ℝ) (b : ℝ) (N : ℕ) :=
  2/(b*N) * ∑ k ∈ Finset.range N, F (k*(2*π)/N)

theorem periodic {F : ℝ → ℝ} (hF : F (2*π) = F 0)
    {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 0 < N) :
    sample F b N = trapezoidal_integral F N 0 (2*π) / (π*b) := by
  cases N with
  | zero => omega
  | succ n =>
    rw [sample,Finset.sum_range_succ',trapezoidal_integral,hF]
    simp only [Nat.succ_sub_one, Nat.cast_zero, zero_mul,zero_div, sub_zero,zero_add,
      Nat.cast_succ]
    generalize (∑ x ∈ Finset.range n, F ((↑x + 1) * (2 * π) / (↑n + 1))) = S
    field_simp
    ring

theorem quadrature {F : ℝ → ℝ} (hF : F (2*π) = F 0)
    (hc : ContDiffOn ℝ 2 F [[0,2*π]]) {M : ℝ}
    (hd : ∀ x, |iteratedDerivWithin 2 F [[0,2*π]] x| ≤ M)
    {b : ℝ} (hb : 0 < b) {N : ℕ} (hN : 0 < N) :
    |sample F b N - continuousReading F b| ≤ 2*π^2/(3*b*N^2) * M := by
  rw [periodic hF hb hN, continuousReading,← sub_div,abs_div,abs_of_pos (by positivity : 0 < π*b)]
  have ht := trapezoidal_error_le_of_c2 hc hd hN
  rw [trapezoidal_error,sub_zero,abs_of_pos (by positivity : 0 < 2*π)] at ht
  exact (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ π*b)).trans_eq (by field_simp; ring)

def curvature (g α a δ : ℝ) :=
  g*a*weight α/2 * (2*a^2/δ^3 + 3*a/δ^2 + 1/δ)

def envelope (q u : ℝ) :=
  4000000 * π^2 * J / (3*1024^2) * (2*q^3 + 3*u*q^2 + u^2*q)

theorem normalize (g α : ℝ) {w a δ : ℝ}
    (hg : 0 < g) (hw : 0 < w) (ha : 0 < a) (hd : 0 < δ) :
    2*π^2/(3*a*1024^2) * curvature g α a δ =
      |leading g α a (100*w)| * envelope (w/δ) (w/a) := by
  have hy : 0 < Wy := by norm_num [Wy]
  rw [curvature,weight_eq,leading,abs_div,abs_neg,abs_mul,abs_mul,abs_mul,abs_of_pos hg,
    abs_of_nonneg (sq_nonneg a),abs_of_pos hy,abs_of_pos (by positivity : 0 < 4*(100*w)^3),
    envelope]
  field_simp
  ring

theorem fraction {q u : ℝ} (hq : q ∈ Set.Icc (0:ℝ) (1/97)) (hu : u ∈ Set.Icc (0:ℝ) 2) :
    envelope q u < 2/3 := by
  have hπ : π^2 < 10 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
  have ha := weight_ratio.1
  have hl : 0 ≤ q := hq.1
  have ht : 0 ≤ u := hu.1
  have hm : envelope q u ≤
      4000000*10*(6/5)/(3*1024^2) * (2*(1/97)^3 + 3*2*(1/97)^2 + 2^2*(1/97)) := by
    unfold envelope
    gcongr
    all_goals first | exact hq.2 | exact hu.2 | exact weight_ratio.2.le
  exact hm.trans_lt (by norm_num)

theorem resolution {F : ℝ → ℝ} {g α w δ : ℝ}
    (hg : 0 < g) (hw : 0 < w) (hα : 0 < α) (hδ : 97*w ≤ δ)
    (hF : F (2*π) = F 0) (hc : ContDiffOn ℝ 2 F [[0,2*π]])
    (hd : ∀ x, |iteratedDerivWithin 2 F [[0,2*π]] x| ≤ curvature g α (w*radius) δ) :
    |sample F (w*radius) 1024 - continuousReading F (w*radius)| <
      |leading g α (w*radius) (100*w)| * (2/3) := by
  have h₁ := (positive hw).2.2.1
  have ha : 0 < w*radius := by linarith
  have hy : 0 < Wy := by norm_num [Wy]
  have hn : 0 < |leading g α (w*radius) (100*w)| := by
    unfold leading
    rw [abs_div,abs_neg]
    positivity
  have ht := quadrature hF hc hd ha (by norm_num : 0 < (1024:ℕ))
  have h₀ : 0 < δ := by linarith
  simp only [Nat.cast_ofNat] at ht
  rw [normalize g α hg hw ha h₀] at ht
  refine ht.trans_lt (mul_lt_mul_of_pos_left (fraction ?_ ?_) hn)
  · exact ⟨by positivity,(div_le_iff₀ h₀).mpr (by linarith)⟩
  · exact ⟨by positivity,(div_le_iff₀ ha).mpr (by linarith)⟩

theorem sample_sign {F : ℝ → ℝ} {g α w δ : ℝ}
    (hg : 0 < g) (hw : 0 < w) (hα : 0 < α) (hδ : 97*w ≤ δ)
    (hF : F (2*π) = F 0) (hc : ContDiffOn ℝ 2 F [[0,2*π]])
    (hd : ∀ x, |iteratedDerivWithin 2 F [[0,2*π]] x| ≤ curvature g α (w*radius) δ)
    (he : |continuousReading F (w*radius) - leading g α (w*radius) (100*w)| ≤
      error g α (w*Kc) (w*radius) (100*w)) :
    sample F (w*radius) 1024 < 0 := by
  have hs := (ReceiverBound.sign hg hw hα le_rfl he).1
  have ht := (abs_lt.mp (resolution hg hw hα hδ hF hc hd)).2
  linarith

end TriOctagon.Contour
