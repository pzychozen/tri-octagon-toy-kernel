module

public import TriOctagon.M2ArcGerm
public import TriOctagon.ABCMixed

/-! Signed amplitude chart with all five normalized coordinates free. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic
open Strip (V reflect)

def arcAt (u : U) (a : ℝ) (x : V) : V :=
  ![a^2 * unscale x 0, a^2 * unscale x 1, a^2 * unscale x 2,
    a * (val u FlipJet.q₁ - a^2 * unscale x 3 * val u FlipJet.q₂),
    a * (val u FlipJet.q₂ + a^2 * unscale x 3 * val u FlipJet.q₁)]

def numeratorAt (u : U) (p : ℝ × V) (i : I) :=
  BranchChart.q (model u (p.1^2*ν p.2)) (arcAt u p.1 p.2) i - reflect (arcAt u p.1 p.2) i

theorem imag_terms (u : U) (x : V) (v : FlipJet.R)
    (hv : ∀ j, val u (v j) / 2 = realPart x j) (b : Bool) :
    M2Series.coordC u v b = source u x b := mixed_exact u x v hv b

open FlipJet M2Series in
theorem real_terms (u : U) (x : V) (v : R)
    (hv : ∀ j, val u (v j) / 2 = realPart x j) (i : Site) :
    val u (gaugedReal₂ v i) = radialMap u (realPart x) i + val u (B i)/2 := by
  have h₁ (v : R) (j : Site) : (im v j).lin = M η j := rfl
  have h₂ (v : R) (j : Site) : (angle v j).lin = (angle zero j).lin := by
    simp only [angle,pair,φ,Odd.add,Odd.diff,Odd.scale,Odd.sin,Odd.atan,Odd.divEven,h₁]
  have h₃ (v : R) (j : Site) : (imag v j).lin = (imag zero j).lin := by
    simp only [imag,Odd.sin,Odd.mulEven,h₂]
  have h₄ (v : R) : (gauge v).lin = (gauge zero).lin := by
    simp only [gauge,Odd.atan,Odd.divEven,h₃]
  have hc (v : R) : gaugedReal₂ v i =
      re₂ v i + FlipJet.sq (im zero i).lin / (2*FlipJet.u i) + FlipJet.u i * (angle zero i).cos₂ +
        FlipJet.u i * (gauge zero).cos₂ + (imag zero i).lin * (gauge zero).sin.lin := by
    simp only [gaugedReal₂,real₂,radius₂,Odd.cos₂,Odd.sin,h₁,h₂,h₃,h₄]
  have hm (j : Site) : val u (v j) = 2*realPart x j := by linarith [hv j]
  rw [B,val_mul,coefficient_two,hc,hc]
  simp only [re₂,JR,sum,radialMap,sumR,val_sub,val_add,val_mul,val_div,zero,
    val_zero,val_one,g_val,coefficient_two,hm]
  ring

end TriOctagon.ABC
