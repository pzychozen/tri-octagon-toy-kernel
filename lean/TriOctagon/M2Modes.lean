module

public import TriOctagon.M2Moving

/-! Resolve the full imaginary part of the quotient in both orthonormal
coordinates. The noncritical correction has direction (-q₂, q₁). -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open BranchChart (basis)
open Alternating (Tri)

def main (x : U) (b : Bool) := if b then val x q₂ else val x q₁
def other (x : U) (b : Bool) := if b then val x q₁ else -val x q₂
def companion (x : U) (Y : ℝ) (i : Site) :=
  Y * (-val x q₂ * basis x false i + val x q₁ * basis x true i)
def coordC (x : U) (v : R) (b : Bool) :=
  val x (dot (basisE b) (fun i => (gaugedImag v i).cub))

variable {x : U} {v : R} {y : ℝ → Tri} {μ : ℝ → ℝ} {ν Y : ℝ}

theorem mode_repr (x : U) (i : Site) :
    mode x i = val x q₁ * basis x false i + val x q₂ * basis x true i := by
  have h₁ : val x (v₁ i) = basis x false i := basis_real x false i
  have h₂ : val x (v₂ i) = basis x true i := basis_real x true i
  simp only [mode,η,val_add,val_mul,h₁,h₂]
  ring

theorem mode_dot (h : Host x) (b : Bool) : BranchChart.dot (basis x b) (mode x) = main x b := by
  obtain ⟨h₁,h₂,h₃,_⟩ := BranchChart.orthogonal (pos h 0)
  unfold BranchChart.dot at h₁ h₂ h₃
  cases b <;> simp only [main,Bool.false_eq_true,↓reduceIte,BranchChart.dot,mode_repr]
  · linear_combination val x q₁*h₁ + val x q₂*h₂
  · linear_combination val x q₁*h₂ + val x q₂*h₃

theorem companion_dot (h : Host x) (b : Bool) (Y : ℝ) :
    BranchChart.dot (basis x b) (companion x Y) = Y * other x b := by
  obtain ⟨h₁,h₂,h₃,_⟩ := BranchChart.orthogonal (pos h 0)
  unfold BranchChart.dot at h₁ h₂ h₃
  cases b <;> simp only [other,Bool.false_eq_true,↓reduceIte,BranchChart.dot,companion]
  · linear_combination -Y*val x q₂*h₁ + Y*val x q₁*h₂
  · linear_combination -Y*val x q₂*h₂ + Y*val x q₁*h₃

theorem mu_companion (h : Host x) (b : Bool) (Y : ℝ) :
    BranchChart.dot (basis x b) (Mu x (companion x Y)) = val x m₂ * Y * other x b := by
  obtain ⟨_,_,_,he,hf⟩ := eigensystem h
  have h₄ (j : Site) : val x (v₁ j) = basis x false j := basis_real x false j
  have h₅ (j : Site) : val x (v₂ j) = basis x true j := basis_real x true j
  simp only [K₁₁,K₁₂,K₂₂,dot,sum,M,val_add,val_mul,h₄,h₅,g_val] at he hf
  cases b <;> simp only [other,Bool.false_eq_true,↓reduceIte,BranchChart.dot,Mu,companion,sumR]
  · linear_combination Y*he
  · linear_combination Y*hf

theorem crit_action (h : Host x) (fx : Mu x x = x) (b : Bool) :
    val x (dot (basisE b) (M η)) = val x m₁ * main x b := by
  have hh (i : Site) : val x (M η i) = val x m₁ * mode x i := by
    rw [← right_mode h fx]
    simp only [M,val_add,val_mul,sum,g_val,Mu,mode,sumR]
  rw [← mode_dot h b]
  simp only [BranchChart.dot,dot,sum,val_add,val_mul,basis_real,hh]
  ring

theorem lin_coord (h : Host x) (fx : Mu x x = x) (v : R) (b : Bool) :
    val x (dot (basisE b) (fun i => (gaugedImag v i).lin)) = - main x b := by
  have he : BranchChart.dot x (basis x b) = 0 := by
    obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal (pos h 0)
    cases b; exact h₁; exact h₂
  have hs := crit_action h fx b
  have hc : (1-9*val x critical)*val x m₁ = -1 := by simpa using (crossing h 0).1
  simp only [dot,sum,val_add,val_mul,basis_real,gauge_first h,BranchChart.dot] at he hs ⊢
  linear_combination (1-9*val x critical)*hs + offset x v*he + main x b*hc

theorem change_coord (h : Host x) (fx : Mu x x = x) (b : Bool) (Y ν : ℝ) :
    BranchChart.dot (basis x b) (changeIm x (companion x Y) ν) =
      -(val x m₂ / val x m₁) * Y * other x b - 9 * val x m₁ * ν * main x b := by
  have he : BranchChart.dot x (basis x b) = 0 := by
    obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal (pos h 0)
    cases b; exact h₁; exact h₂
  have hs := crit_action h fx b
  have ht := mu_companion h b Y
  have hc : (1-9*val x critical)*val x m₂ = -(val x m₂ / val x m₁) := by
    simpa [neg_div] using (crossing h 0).2.1
  simp only [dot,sum,val_add,val_mul,basis_real,BranchChart.dot,changeIm,slope_formula h] at he hs ht ⊢
  linear_combination (1-9*val x critical)*ht - 9*ν*hs + Y*other x b*hc +
    (common x (companion x Y) ν - adjust x (companion x Y) ν)*he

theorem Input.imag_coord (hy : Input x v (companion x Y) y)
    (h : Host x) (fx : Mu x x = x) (hp : E2 μ 0 ν) (b : Bool) :
    O3 (fun t => BranchChart.dot (basis x b) (fun i => (output x y μ t i).im))
      (-main x b) (coordC x v b + (-(val x m₂ / val x m₁) * Y * other x b -
        9 * val x m₁ * ν * main x b)) := by
  have hp' := shift_dot (x:=x) (f:=fun t i => (output x y μ t i).im)
    (p:=gaugedImag v) (δ:=changeIm x (companion x Y) ν) (basisE b)
    (fun i => (hy.moving h fx hp i).2)
  simp only [Shift,basis_real,lin_coord h fx,change_coord h fx] at hp'
  exact hp'

end TriOctagon.M2Series
