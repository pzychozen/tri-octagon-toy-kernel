module

public import TriOctagon.M2Modes

/-! Division by the vanishing powers is justified by the bounded
remainders in the moving jet. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Alternating (Tri)

variable {f : ℝ → ℝ} {a b : ℝ}

theorem Bound.square_limit (h : Bound f) :
    Tendsto (fun t => t^2 * f t) (𝓝 0) (𝓝 0) := by
  obtain ⟨A,hA⟩ := h
  apply squeeze_zero_norm' (a := fun t => |t|^2 * A)
  · filter_upwards [hA] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  · simpa using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).abs.pow 2).mul_const A

theorem E2.divide (h : E2 f a b) :
    Tendsto (fun t => (f t-a)/t^2) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨r,hr,H⟩ := h
  have hs : Tendsto (fun t => b + t^2*r t) (𝓝 0) (𝓝 b) := by
    simpa using (tendsto_const_nhds (x:=b)).add hr.square_limit
  apply (hs.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  have he : 0 < t := hp
  rw [ht]
  field_simp
  ring

theorem O3.divide (h : O3 f a b) :
    Tendsto (fun t => (f t-t*a)/t^3) (𝓝[>] 0) (𝓝 b) := by
  obtain ⟨q,hq,H⟩ := h
  apply hq.divide.congr'
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  have he : 0 < t := hp
  rw [ht]
  field_simp

theorem unit_mode {x : U} (h : Host x) : BranchChart.dot (mode x) (mode x) = 1 := by
  have h₁ := mode_dot h false
  have h₂ := mode_dot h true
  have he := (eigensystem h).1
  simp only [main,Bool.false_eq_true,↓reduceIte,BranchChart.dot,mode_repr] at h₁ h₂ ⊢
  linear_combination val x q₁*h₁ + val x q₂*h₂ + he

variable {x z : U} {v : R} {y : ℝ → Tri} {μ : ℝ → ℝ} {ν : ℝ}

theorem Input.read_jet (hy : Input x v z y) (h : Host x) :
    O3 (fun t => BranchChart.dot (mode x) (fun i => (y t i).im)) 1 (BranchChart.dot (mode x) z) := by
  have hs (i : Site) := (hy.im i).scale (mode x i)
  have ht := ((hs 0).add (hs 1)).add (hs 2)
  rw [← unit_mode h]
  exact ht

/-- Both the input and the output use the current state, projected in
the same critical coordinate. The unknown cubic embedding cancels. -/
theorem Input.exchange_jet (hy : Input x v z y) (h : Host x) (fx : Mu x x = x) (hp : E2 μ 0 ν) :
    O3 (fun t => BranchChart.dot (mode x) (fun i => (output x y μ t i).im) +
      BranchChart.dot (mode x) (fun i => (y t i).im)) 0
      (val x (projected v) - 9*val x m₁*ν) := by
  have ht := (hy.moving_projection h fx hp).add (hy.read_jet h)
  rw [neg_add_cancel,show val x (projected v) - BranchChart.dot (mode x) z - 9*val x m₁*ν +
      BranchChart.dot (mode x) z = val x (projected v) - 9*val x m₁*ν by ring] at ht
  exact ht

theorem Input.exchange_limit (hy : Input x w z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) :
    Tendsto (fun t => (BranchChart.dot (mode x) (fun i => (output x y μ t i).im) +
      BranchChart.dot (mode x) (fun i => (y t i).im))/t^3)
      (𝓝[>] 0) (𝓝 (val x c - 9*val x m₁*ν)) := by
  simpa only [mul_zero,sub_zero,c] using (hy.exchange_jet h fx hp).divide

end TriOctagon.M2Series
