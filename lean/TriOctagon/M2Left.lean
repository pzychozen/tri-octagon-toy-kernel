module

public import TriOctagon.M2Linear

/-! The full three-channel imaginary compression is symmetric, and the
host is its axial eigenvector. Extend the critical mode to all inputs. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet

theorem symmetric (x y z : U) :
    BranchChart.dot y (Mu x z) = BranchChart.dot z (Mu x y) := by
  unfold BranchChart.dot Mu sumR
  ring

variable {x : U}
def mode (x : U) : U := fun i => val x (η i)

theorem right_mode (h : Host x) (fx : Mu x x = x) (i : Site) :
    Mu x (mode x) i = val x m₁ * mode x i := by
  let r : U := fun i => Mu x (mode x) i - val x m₁ * mode x i
  obtain ⟨h₁,h₂,h₃,_⟩ := BranchChart.orthogonal (pos h 0)
  obtain ⟨_,he,hf,_⟩ := eigensystem h
  have h₄ (j : Site) : val x (v₁ j) = BranchChart.basis x false j := basis_real x false j
  have h₅ (j : Site) : val x (v₂ j) = BranchChart.basis x true j := basis_real x true j
  simp only [K₁₁,K₁₂,K₂₂,dot,sum,M,val_add,val_mul,h₄,h₅,g_val] at he hf
  unfold BranchChart.dot at h₁ h₂ h₃
  have e₁ : BranchChart.dot (BranchChart.basis x false) r = 0 := by
    simp only [BranchChart.dot,r,Mu,mode,sumR,η,val_add,val_mul,h₄,h₅]
    linear_combination he - val x m₁*val x q₁*h₁ - val x m₁*val x q₂*h₂
  have e₂ : BranchChart.dot (BranchChart.basis x true) r = 0 := by
    simp only [BranchChart.dot,r,Mu,mode,sumR,η,val_add,val_mul,h₄,h₅]
    linear_combination hf - val x m₁*val x q₁*h₂ - val x m₁*val x q₂*h₃
  have e₃ : BranchChart.dot x r = 0 := by
    have ho := normal_component h
    have hs := symmetric x x (mode x)
    rw [fx] at hs
    simp only [dot,sum,val_add,val_mul,u,val_coord] at ho
    simp only [BranchChart.dot,r,mode] at hs ⊢
    linear_combination hs + (1-val x m₁)*ho
  exact sub_eq_zero.mp (congrFun (BranchChart.span (pos h 0) e₁ e₂ e₃) i)

theorem left_mode (h : Host x) (fx : Mu x x = x) (z : U) :
    BranchChart.dot (fun i => val x (η i)) (Mu x z) =
      val x m₁ * BranchChart.dot (fun i => val x (η i)) z := by
  change BranchChart.dot (mode x) _ = _ * BranchChart.dot (mode x) z
  rw [symmetric]
  simp only [BranchChart.dot,right_mode h fx]
  ring

end TriOctagon.M2Series
