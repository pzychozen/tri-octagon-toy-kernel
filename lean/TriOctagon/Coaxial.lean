module

public import TriOctagon.AngularWindow

/-! Coaxial control. All distances and readings refer to the aligned pair,
with positive gain and orientation fixed as in the manuscript. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Coaxial
open scoped Real
open intervalIntegral

def distSq (a b z t : ℝ) := a^2+b^2+z^2-2*a*b*Real.cos t
def weight (a b z t : ℝ) := Real.cos t/√(distSq a b z t)
def reading (a b z g j : ℝ) :=
  g*j*a/(2*π*b)*(∫ t in (0:ℝ)..2*π, weight a b z t)
def tangent (a b z g j θ : ℝ) :=
  g*j*a/(4*π)*(∫ t in (0:ℝ)..2*π, weight a b z (t-θ))

variable {a b z : ℝ}

theorem geometry (a b z φ θ : ℝ) :
    (a*Real.cos φ-b*Real.cos θ)^2+(a*Real.sin φ-b*Real.sin θ)^2+z^2 =
      distSq a b z (φ-θ) ∧
    (-Real.sin φ)*(-Real.sin θ)+Real.cos φ*Real.cos θ = Real.cos (φ-θ) := by
  rw [distSq,Real.cos_sub]
  exact ⟨by linear_combination a^2*Real.sin_sq_add_cos_sq φ + b^2*Real.sin_sq_add_cos_sq θ,by ring⟩

theorem clearance (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) (t : ℝ) :
    0 < distSq a b z t := by
  unfold distSq
  nlinarith [sq_nonneg (a-b),sq_pos_of_ne_zero hz,
    mul_nonneg (mul_pos ha hb).le (sub_nonneg.mpr (Real.cos_le_one t))]

theorem periodic (a b z : ℝ) : Function.Periodic (weight a b z) (2*π) := by
  intro x
  simp [weight,distSq]

theorem pair (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) (t : ℝ) (hc : 0 < Real.cos t) :
    0 < weight a b z t + weight a b z (t+π) := by
  have h := Real.sqrt_pos.mpr (clearance ha hb hz t)
  have e : distSq a b z t < distSq a b z (t+π) := by
    rw [distSq,distSq,Real.cos_add_pi]
    linarith [show 0 < 2*a*b*Real.cos t by positivity]
  have k := Real.sqrt_lt_sqrt (clearance ha hb hz t).le e
  rw [weight,weight,Real.cos_add_pi,neg_div,← sub_eq_add_neg]
  exact sub_pos.mpr (div_lt_div_of_pos_left hc h k)

theorem positive (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) :
    0 < ∫ t in (0:ℝ)..2*π, weight a b z t := by
  have h : Continuous (weight a b z) := by
    unfold weight
    exact Real.continuous_cos.div (by unfold distSq;fun_prop)
      (fun t => (Real.sqrt_pos.mpr (clearance ha hb hz t)).ne')
  have h' : Continuous (fun t => weight a b z (t+π)) := h.comp (continuous_id'.add continuous_const)
  have hh : 0 < ∫ t in -(π/2)..π/2, weight a b z t + weight a b z (t+π) := by
    apply integral_pos (by linarith [Real.pi_pos]) (h.add h').continuousOn
    · intro t ht
      change 0 ≤ weight a b z t + weight a b z (t+π)
      rcases (Real.cos_nonneg_of_mem_Icc (Set.Ioc_subset_Icc_self ht)).eq_or_lt with he|hp
      · simp [weight,Real.cos_add_pi,← he]
      · exact (pair ha hb hz _ hp).le
    · exact ⟨0,⟨by linarith [Real.pi_pos],by positivity⟩,pair ha hb hz _ (by simp)⟩
  rw [integral_add (h.intervalIntegrable _ _) (h'.intervalIntegrable _ _),
    integral_comp_add_right,show -(π/2)+π = π/2 by ring,
    integral_add_adjacent_intervals (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    show π/2+π = -(π/2)+2*π by ring,(periodic a b z).intervalIntegral_add_eq _ 0,zero_add] at hh
  exact hh

theorem sign (ha : 0 < a) (hb : 0 < b) (hz : z ≠ 0) {g : ℝ} (hg : 0 < g) (j : ℝ) :
    (0 < reading a b z g j ↔ 0 < j) ∧ (reading a b z g j = 0 ↔ j = 0) ∧
    (reading a b z g j < 0 ↔ j < 0) ∧ reading a b z g (-j) = -reading a b z g j := by
  have he (x : ℝ) : reading a b z g x = x*reading a b z g 1 := by unfold reading;ring
  have hp : 0 < reading a b z g 1 :=
    mul_pos (by positivity) (positive ha hb hz)
  rw [he j,he (-j)]
  simp [hp.ne',mul_pos_iff_of_pos_right hp]
  exact ⟨fun hn => lt_of_not_ge fun he => (not_le.mpr hn) (mul_nonneg he hp.le),
    fun hn => mul_neg_of_neg_of_pos hn hp⟩

theorem rim (a b z g j θ : ℝ) :
    reading a b z g j = (2/b)*tangent a b z g j θ := by
  rw [reading,tangent,integral_comp_sub_right,show 2*π-θ = (0-θ)+2*π by ring,
    (periodic a b z).intervalIntegral_add_eq _ 0,zero_add]
  ring

theorem centre (a z : ℝ) :
    (∫ t in (0:ℝ)..2*π, -Real.sin t/√(a^2+z^2)) = 0 ∧
    (∫ t in (0:ℝ)..2*π, Real.cos t/√(a^2+z^2)) = 0 := by
  have h := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*π)
    (fun x _ => Real.hasDerivAt_cos x) ((Real.continuous_sin.neg).intervalIntegrable _ _)
  have k := integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 2*π)
    (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _)
  simp [integral_div,h,k]

end TriOctagon.Coaxial
