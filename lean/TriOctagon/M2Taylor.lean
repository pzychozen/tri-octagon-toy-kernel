module

public import TriOctagon.M2Gauge

/-! A scalar Taylor estimate for the actual five-coordinate quotient
evaluated on the quadratic embedding. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology

variable {x : U}

def trace (x : U) (v : R) (t : ℝ) : Strip.V :=
  ![t^2*(val x (v 0)/2),t^2*(val x (v 1)/2),t^2*(val x (v 2)/2),t*val x q₁,t*val x q₂]

def read (x : U) (z : Strip.V) := val x q₁ * z 3 + val x q₂ * z 4

theorem trace_read (h : Host x) (v : R) (t : ℝ) : read x (trace x v t) = t := by
  change val x q₁ * (t*val x q₁) + val x q₂ * (t*val x q₂) = t
  linear_combination t * (eigensystem h).1

theorem slice_trace (x : U) (v : R) (t : ℝ) :
    BranchChart.slice x (trace x v t) = curve x v t := by
  have h₁ (i : Site) : val x (v₁ i) = BranchChart.basis x false i := basis_real x false i
  have h₂ (i : Site) : val x (v₂ i) = BranchChart.basis x true i := basis_real x true i
  funext i
  apply Complex.ext
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;> norm_num [BranchChart.slice,trace,curve]
    simp [show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide]
  · change BranchChart.basis x false i * (t*val x q₁) + BranchChart.basis x true i * (t*val x q₂) =
      t * val x (η i)
    simp only [η,val_add,val_mul,h₁,h₂]
    ring

theorem read_proj (x : U) (y : Alternating.Tri) :
    read x (BranchChart.proj x y) =
      BranchChart.dot (fun i => val x (η i)) (fun i => (y i).im) := by
  have h₁ (i : Site) : val x (v₁ i) = BranchChart.basis x false i := basis_real x false i
  have h₂ (i : Site) : val x (v₂ i) = BranchChart.basis x true i := basis_real x true i
  change val x q₁ * BranchChart.dot (BranchChart.basis x false) (fun i => (y i).im) +
    val x q₂ * BranchChart.dot (BranchChart.basis x true) (fun i => (y i).im) = _
  simp only [η,val_add,val_mul,h₁,h₂,BranchChart.dot]
  ring

theorem read_q (x : U) (v : R) (t : ℝ) :
    read x (BranchChart.q (model x) (trace x v t)) = response x v t := by
  have hu : (model x).u = x := rfl
  rw [BranchChart.q,hu,slice_trace,read_proj]
  rfl

theorem trace_jet (h : Host x) (fx : Mu x x = x) (v : R) :
    O3 (fun t => read x (BranchChart.q (model x) (trace x v t))) (-1) (val x (projected v)) := by
  simp only [read_q]
  exact response_jet h fx v

theorem real_residual (h : Host x) (fx : Mu x x = x) (i : Site) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), |(result x w t i).re - (curve x w t i).re| ≤ C * |t|^4 := by
  obtain ⟨r,⟨C,hr⟩,H⟩ := (gauge_jet h fx w i).1
  rw [quadratic_projection h i] at H
  refine ⟨C,?_⟩
  filter_upwards [hr,H] with t a b
  rw [b,curve,add_sub_cancel_left,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right a (by positivity)

theorem finite_remainder (h : Host x) (fx : Mu x x = x) :
    0.0865248497217 < val x c ∧ val x c < 0.0865248497219 ∧
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      |read x (BranchChart.q (model x) (trace x w t)) - (-t + val x c*t^3)| ≤ C*|t|^5 := by
  refine ⟨(coefficient_real h).2.2.1,(coefficient_real h).2.2.2,?_⟩
  simpa only [neg_one_mul,c] using (trace_jet h fx w).remainder

theorem pinned_remainder :
    ∃! x : U, Host x ∧ Mu x x = x ∧
    0.0865248497217 < val x c ∧ val x c < 0.0865248497219 ∧
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      |read x (BranchChart.q (model x) (trace x w t)) - (-t + val x c*t^3)| ≤ C*|t|^5 := by
  obtain ⟨x,⟨h,fx⟩,hu⟩ := unique_host
  have he := (host_model x).trans fx
  exact ⟨x,⟨h,he,finite_remainder h he⟩,fun y hy => hu y ⟨hy.1,(host_model y).symm.trans hy.2.1⟩⟩

end TriOctagon.M2Series
