import Axis

/-! Exact rate of approach to the end of the signed Fourier segment.
No prime hypothesis is required for this analytic step. -/
noncomputable section
namespace TriOctagon.VesicaRates
open Filter VesicaAxis
open scoped Topology

def factor (t : ℝ) := (t^2 + 2) / ((1+t)*(3*t^2 + 2))

theorem chord (t : ℝ) :
    1/16 - ratio t = (1-t)*((1+t)*(3*t^2+2))/(400*(t^2+2)) := by
  rw [← landmarks.2.1, change]
  field_simp
  ring

theorem exact_gap {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (h : ratio t = (p-15)/(16*p+14)) :
    1-t = 6350/(16*p+14)*factor t := by
  have eq := chord t
  rw [h] at eq
  unfold factor
  field_simp at eq ⊢
  linarith only [eq]

theorem factor_le {t : ℝ} (ht : 0 ≤ t) : factor t ≤ 1 := by
  rw [factor,div_le_iff₀ (by positivity), one_mul]
  nlinarith only [mul_nonneg ht (show 0 ≤ 3*t^2+2 by positivity),sq_nonneg t]

theorem coarse {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (h : ratio t = (p-15)/(16*p+14)) :
    1-t ≤ 6350*p⁻¹ := by
  rw [exact_gap ht hp h]
  refine le_trans (mul_le_of_le_one_right (by positivity) (factor_le ht)) ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) hp (by linarith only [hp])

theorem exact_scaled {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p)
    (h : ratio t = (p-15)/(16*p+14)) :
    p*(1-t) = 6350/(16+14*p⁻¹)*factor t := by
  rw [exact_gap ht hp h, ← mul_assoc]
  congr 1
  field_simp

variable {α : Type*} {F : Filter α} {p t : α → ℝ}

theorem approach (hp : Tendsto p F atTop)
    (h : ∀ᶠ i in F, t i ∈ Set.Icc (0:ℝ) 1 ∧ ratio (t i) = (p i-15)/(16*p i+14)) :
    Tendsto t F (𝓝 1) := by
  have inv : Tendsto (fun i => (p i)⁻¹) F (𝓝 0) := tendsto_inv_atTop_zero.comp hp
  have low : Tendsto (fun i => 1 - 6350*(p i)⁻¹) F (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (inv.const_mul 6350)
  apply low.squeeze' tendsto_const_nhds
  · filter_upwards [h, hp.eventually (eventually_gt_atTop 0)] with i hi pi
    exact sub_le_comm.mp (coarse hi.1.1 pi hi.2)
  · filter_upwards [h] with i hi
    exact hi.1.2

theorem sharp (hp : Tendsto p F atTop)
    (h : ∀ᶠ i in F, t i ∈ Set.Icc (0:ℝ) 1 ∧ ratio (t i) = (p i-15)/(16*p i+14)) :
    Tendsto (fun i => p i * (1-t i)) F (𝓝 (1905/16)) := by
  have inv : Tendsto (fun i => (p i)⁻¹) F (𝓝 0) := tendsto_inv_atTop_zero.comp hp
  have ht := approach hp h
  have ff : ContinuousAt factor 1 := by
    unfold factor
    fun_prop (disch := norm_num)
  have c : ContinuousAt (fun x : ℝ => 6350 / (16+14*x)) 0 := by
    fun_prop (disch := norm_num)
  have lim := (c.tendsto.comp inv).mul (ff.tendsto.comp ht)
  have val : 6350 / (16+14*(0:ℝ)) * factor 1 = 1905/16 := by norm_num [factor]
  rw [← val]
  refine lim.congr' ?_
  filter_upwards [h, hp.eventually (eventually_gt_atTop 0)] with i hi pi
  exact (exact_scaled hi.1.1 pi hi.2).symm

#print axioms approach
#print axioms sharp

end TriOctagon.VesicaRates
