module

public import TriOctagon.M2Pre

/-! The slaved Taylor jet has exactly the critical linear multiplier.
The component parallel to the host vanishes upon transverse projection. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet

theorem neighbors (v : U) (i : Site) : v (i-1)+v (i+1) = sumR v - v i := by
  have he : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases he i with rfl|rfl|rfl
  · rw [show (0:Site)-1=2 by decide,zero_add,sumR]
    ring
  · rw [sub_self,show (1:Site)+1=2 by decide,sumR]
    ring
  · rw [show (2:Site)-1=1 by decide,show (2:Site)+1=0 by decide,sumR]
    ring

def offset (x : U) (v : R) := 3 * val x critical *
  sumR (fun i => val x (M η i) / x i) - val x (gauge v).lin

variable {x : U}

theorem gauge_first (h : Host x) (v : R) (i : Site) :
    val x (gaugedImag v i).lin =
      (1-9*val x critical) * val x (M η i) + offset x v * x i := by
  have hp := pos h i
  let f := fun j => val x (M η j) / x j
  have he : f i * x i = val x (M η i) := div_mul_cancel₀ _ hp.ne'
  simp only [gaugedImag,imag,angle,pair,φ,im,Odd.mulEven,Odd.diff,Odd.add,Odd.scale,Odd.sin,
    Odd.atan,Odd.divEven,val_mul,val_sub,val_add,val_div,val_one,coefficient_three,u,
    val_coord,offset]
  linear_combination 3 * val x critical * x i * (neighbors f i) +
    (1-9*val x critical) * he

theorem normal_component (h : Host x) :
    val x (dot η u) = 0 := by
  obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal (pos h 0)
  have h₃ (i : Site) : val x (v₁ i) = BranchChart.basis x false i := basis_real x false i
  have h₄ (i : Site) : val x (v₂ i) = BranchChart.basis x true i := basis_real x true i
  simp only [dot,sum,u,η,val_mul,val_add,val_coord,h₃,h₄]
  unfold BranchChart.dot at h₁ h₂
  linear_combination val x q₁*h₁ + val x q₂*h₂

theorem critical_action (h : Host x) :
    val x (dot η (M η)) = val x m₁ := by
  obtain ⟨ha,hb,hc,_⟩ := eigensystem h
  have he : val x (dot η (M η)) = val x K₁₁ * val x q₁ ^ 2 +
      2 * val x K₁₂ * val x q₁ * val x q₂ + val x K₂₂ * val x q₂ ^ 2 := by
    simp only [K₁₁,K₁₂,K₂₂,dot,sum,M,η,val_mul,val_add]
    ring
  rw [he]
  linear_combination val x q₁ * hb + val x q₂ * hc + val x m₁ * ha

theorem linear_projection (h : Host x) (v : R) :
    val x (dot η (fun i => (gaugedImag v i).lin)) = -1 := by
  have he : val x (dot η (fun i => (gaugedImag v i).lin)) =
      (1-9*val x critical) * val x (dot η (M η)) + offset x v * val x (dot η u) := by
    simp only [dot,sum,val_add,val_mul,gauge_first h,u,val_coord]
    ring
  rw [he,critical_action h,normal_component h,mul_zero,add_zero]
  simpa using (crossing h 0).1

theorem quadratic_projection (h : Host x) (i : Site) :
    val x (gaugedReal₂ w i) = val x (w i)/2 := by
  have h₁ (v : R) (j : Site) : (im v j).lin = M η j := rfl
  have h₂ (v : R) (j : Site) : (angle v j).lin = (angle zero j).lin := by
    simp only [angle,pair,φ,Odd.add,Odd.diff,Odd.scale,Odd.sin,Odd.atan,Odd.divEven,h₁]
  have h₃ (v : R) (j : Site) : (imag v j).lin = (imag zero j).lin := by
    simp only [imag,Odd.sin,Odd.mulEven,h₂]
  have h₄ (v : R) : (gauge v).lin = (gauge zero).lin := by
    simp only [gauge,Odd.atan,Odd.divEven,h₃]
  have hc (v : R) : gaugedReal₂ v i =
      re₂ v i + FlipJet.sq (im zero i).lin / (2*u i) + u i * (angle zero i).cos₂ +
        u i * (gauge zero).cos₂ + (imag zero i).lin * (gauge zero).sin.lin := by
    simp only [gaugedReal₂,real₂,radius₂,Odd.cos₂,Odd.sin,h₁,h₂,h₃,h₄]
  have he : val x (gaugedReal₂ w i) - val x (gaugedReal₂ zero i) =
      radialMap x (fun j => val x (w j)) i / 2 := by
    rw [hc,hc]
    simp only [re₂,JR,sum,radialMap,sumR,val_sub,val_add,val_mul,val_div,zero,
      val_zero,val_one,g_val,coefficient_two]
    ring
  have hs := slaving h i
  rw [B,val_mul,coefficient_two] at hs
  linarith only [hs,he]

end TriOctagon.M2Series
