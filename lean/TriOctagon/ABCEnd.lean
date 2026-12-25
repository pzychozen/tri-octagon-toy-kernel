module

public import TriOctagon.ABCChart

/-! Reconstruct the entire selected endpoint enclosure and compare it
with every face of the exact repaired M3 trap, in the positive parity. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open Alternating FlipArithmetic Boxes ZInterval
open scoped Matrix

def lastBox (i : I) : Box :=
  ⟨endpointTarget i * 10^10 / 3 - 3*10^22 - 1,endpointTarget i * 10^10 / 3 + 3*10^22 + 1⟩
def lastUnscaled (i : I) := times (lastBox i) ⟨weight i * 10^26,weight i * 10^26⟩
def lastT := times ⟨5*10^27,5*10^27⟩ (invert (lastUnscaled 4))
def images : I → Box :=
  let a := (eval FlipJet.q₁).v
  let b := (eval FlipJet.q₂).v
  let y := times lastT (lastUnscaled 3)
  ![times lastT (lastUnscaled 0),times lastT (lastUnscaled 1),times lastT (lastUnscaled 2),
    times (root lastT) (minus a (times y b)),times (root lastT) (plus b (times y a))]

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem checked : ∀ i : I, StripEndpoint.endInt i*10^18-3*10^24 ≤ (images i).lo ∧
    (images i).hi ≤ StripEndpoint.endInt i*10^18+3*10^24 := by decide +kernel

variable {u : U} {x : Strip.V}

theorem final_unscale (hx : dist x (vector endpointTarget) ≤ 3/10^8) (i : I) :
    In (lastUnscaled i) (unscale x i) := by
  have he := norm_le_pi_norm (x - vector endpointTarget) i
  rw [← dist_eq_norm,Pi.sub_apply,Real.norm_eq_abs] at he
  have hp := abs_le.mp (he.trans hx)
  apply In.mul
  · fin_cases i <;> norm_num [In,lastBox,vector,endpointTarget,denom,S] at hp ⊢ <;>
      constructor <;> linarith
  · norm_num [units,In,S]
    constructor <;> linarith

theorem reconstruction (hu : Host u) (hx : dist x (vector endpointTarget) ≤ 3/10^8)
    (i : I) : In (images i) (chart u (1/200) x i) := by
  have hx' := final_unscale hx
  have ht : In lastT (t (1/200) x) := by
    rw [t,div_eq_mul_inv]
    exact In.mul (by norm_num [In,S]) (reciprocal (hx' 4) (by decide +kernel))
  have hr := radical ht (by decide +kernel)
  have ha := sound hu FlipJet.q₁ (by decide +kernel)
  have hb := sound hu FlipJet.q₂ (by decide +kernel)
  fin_cases i
  · exact ht.mul (hx' 0)
  · exact ht.mul (hx' 1)
  · exact ht.mul (hx' 2)
  · exact hr.mul (ha.sub ((ht.mul (hx' 3)).mul hb))
  · exact hr.mul (hb.add ((ht.mul (hx' 3)).mul ha))

theorem containment (hu : Host u) (hx : dist x (vector endpointTarget) ≤ 3/10^8) :
    StripEndpoint.Up (chart u (1/200) x) := by
  apply StripEndpoint.strict
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have he := reconstruction hu hx i
  have hp : ((StripEndpoint.endInt i:ℝ)*10^18-3*10^24 ≤ (images i).lo) ∧
      ((images i).hi:ℝ) ≤ (StripEndpoint.endInt i:ℝ)*10^18+3*10^24 := by
    exact_mod_cast checked i
  unfold In S at he
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le,StripEndpoint.target]
  constructor <;> linarith only [he.1,he.2,hp.1,hp.2]

theorem endpoint {f : ℝ → Strip.V} (hu : Host u) (hi : Inputs (residual u))
    (hf : Graph (residual u) f)
    (h : Holds endpointResidual (residual u (1/200) (vector endpointTarget))) :
    StripEndpoint.Up (branch u f (1/200)) ∧
    BranchChart.q (model u (1/200)) (BranchChart.q (model u (1/200))
      (branch u f (1/200))) = branch u f (1/200) := by
  have he := (ABC.oriented hu hf (μ:=1/200) (by norm_num [positive])).1
  refine ⟨containment hu (refined_end hi hf h),?_⟩
  rw [he,BranchChart.equivariant,he,Strip.involution]

end TriOctagon.ABC
