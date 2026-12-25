module

public import TriOctagon.Mild
public import Mathlib.Analysis.ODE.Gronwall

/-! Reciprocal linear and quadratic couplings in the energy inner product. -/
@[expose] public section
namespace TriOctagon.Mild
open Set
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : E →L[ℝ] E) (D : E →L[ℝ] E →L[ℝ] E)

def powerPort (x : E) := A x + D x x

theorem port_estimate {r : ℝ} {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖powerPort A D x - powerPort A D y‖ ≤ (‖A‖ + 2*‖D‖*r) * ‖x-y‖ := by
  have he : powerPort A D x - powerPort A D y = A (x-y) + D x (x-y) + D (x-y) y := by
    simp only [powerPort,map_sub,sub_apply]
    abel
  have hl := (D.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hr := mul_le_mul (D.le_opNorm (x-y)) hy (norm_nonneg _) (by positivity)
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) ((D (x-y)).le_opNorm y)).trans
  have hp := ((D x).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  exact (add_le_add (add_le_add (A.le_opNorm _) hp) hr).trans (by ring_nf; exact le_rfl)

theorem skew_port
    (ha : ∀ x, ⟪x,A x⟫ = 0) (hd : ∀ x, ⟪x,D x x⟫ = 0) :
    Port (powerPort A D) := by
  refine ⟨by unfold powerPort; fun_prop,fun x => by rw [powerPort,inner_add_right,ha,hd,add_zero],?_⟩
  intro r hr
  let k := ‖A‖ + 2*‖D‖*r
  have hk : 0 ≤ k := by unfold k; positivity
  refine ⟨⟨k,hk⟩,⟨k*r,by positivity⟩,lipschitzOnWith_iff_dist_le_mul.mpr ?_,?_⟩
  · intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    exact port_estimate A D hx hy
  · intro x hx
    have h := port_estimate A D hx (show ‖(0:E)‖ ≤ r by simpa using hr.le)
    rw [show powerPort A D 0 = 0 by simp [powerPort],sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx hk)

-- The pressure work, the source debit and the receiver credit occur in the same
-- Hilbert inner product. The quadratic source has J(x)x = 2 f(x).
theorem paired {source pressure receiver jac : ℝ} (hj : jac = 2*source)
    (n m : ℝ) :
    -(n/2)*jac*pressure + pressure*(n*source-m*receiver) + m*receiver*pressure = 0 := by
  rw [hj]
  ring

variable [CompleteSpace E]
theorem coupling {S : ℝ → E ≃ₗᵢ[ℝ] E} (hs : Free S)
    (ha : ∀ x, ⟪x,A x⟫ = 0) (hd : ∀ x, ⟪x,D x x⟫ = 0) (x : E) :
    ∃! v, Trajectory S (powerPort A D) x v ∧ ∀ t, ‖v t‖ = ‖x‖ := by
  have p := skew_port A D ha hd
  obtain ⟨v,hv,hu⟩ := existence hs p x
  exact ⟨v,⟨hv,conserved hs p hv⟩,fun w hw => hu w hw.1⟩

theorem dependence {S : ℝ → E ≃ₗᵢ[ℝ] E} {B : E → E}
    (h : Free S) (b : Port B) {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ∀ u v,
      Trajectory S B x u → Trajectory S B y v → ∀ t : ℝ, 0 ≤ t →
      dist (u t) (v t) ≤ dist x y * Real.exp (K*t) := by
  obtain ⟨K,_,H⟩ := (law h b).localBounds r hr
  refine ⟨K,fun x y hx hy u v hu hv t ht => ?_⟩
  have du := derivative h b hu
  have dv := derivative h b hv
  have h0 : S (-0) (u 0) = x := by simpa using rewind h hu 0
  have h1 : S (-0) (v 0) = y := by simpa using rewind h hv 0
  have he := dist_le_of_trajectories_ODE_of_mem (v := frame S B)
    (f := fun s => S (-s) (u s)) (g := fun s => S (-s) (v s))
    (s := fun _ => {z | ‖z‖ ≤ r}) (a := 0) (b := t) (K := K) (δ := dist x y)
    (fun s _ => (H s).1)
    (fun s _ => (du s).continuousAt.continuousWithinAt)
    (fun s _ => (du s).hasDerivWithinAt)
    (fun s _ => by change ‖S (-s) (u s)‖ ≤ r; rw [LinearIsometryEquiv.norm_map,conserved h b hu]; exact hx)
    (fun s _ => (dv s).continuousAt.continuousWithinAt)
    (fun s _ => (dv s).hasDerivWithinAt)
    (fun s _ => by change ‖S (-s) (v s)‖ ≤ r; rw [LinearIsometryEquiv.norm_map,conserved h b hv]; exact hy)
    (by rw [h0,h1]) t ⟨ht,le_rfl⟩
  simpa only [sub_zero,(S (-t)).isometry.dist_eq] using he

end TriOctagon.Mild
