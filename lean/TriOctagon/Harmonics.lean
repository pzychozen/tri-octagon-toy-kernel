module

public import TriOctagon.ZeroStratum
public import TriOctagon.Graph

/-! Frozen phase convention and separation from first-harmonic models.
The dates of archived sources are documentary evidence. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Harmonics
open Native Coherence
open scoped Real ComplexConjugate

def phases (h : ℝ) (v : State 3) : State 3 := fun i => cis (h * (v i).arg)
def order (h : ℝ) (v : State 3) := Graph.mean (phases h v)

theorem local_field (v : State 3) (i j : ZMod 3) :
    (phases 3 v j * conj (phases 3 v i)).im = pair (v i) (v j) := by
  rw [phases,phases,cis_sub,cis,Complex.exp_ofReal_mul_I_im,pair,mul_sub]

theorem kick_order (v : State 3) (i : ZMod 3) (l : ℝ) :
    kick l v i = 3*l*(order 3 v * conj (phases 3 v i)).im := by
  have h : 3*order 3 v = phases 3 v (i-1) + phases 3 v (i+1) + phases 3 v i := by
    have he := Graph.lap_total (phases 3 v) i
    rw [lap] at he
    unfold order Graph.mean
    linear_combination -he
  have he : ((3:ℂ)*order 3 v * conj (phases 3 v i)).im =
      pair (v i) (v (i-1)) + pair (v i) (v (i+1)) := by
    rw [h, add_mul, add_mul,Complex.add_im,Complex.add_im,local_field,local_field,
      local_field,pair_self,add_zero]
  rw [mul_assoc,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,add_zero] at he
  rw [kick,← he]
  ring

theorem historical_difference :
    let v : State 3 := fun j => if j = 0 then 1 else Complex.I
    let first := Real.sin ((v 1).arg-(v 0).arg) + Real.sin ((v 2).arg-(v 0).arg)
    first = 2 ∧ kick 1 v 0 = -2 ∧ first / 3 ≠ kick 1 v 0 := by
  have h : (0:ZMod 3)-1 ≠ 0 := by decide
  have ht : (2:ZMod 3) ≠ 0 := by decide
  norm_num [kick,pair,h,ht,Real.sin_three_mul,Real.sin_pi_div_two,Complex.arg_I]

theorem amplitude_only (eps g : ℝ) (k : Wells 3) (x : State 3) :
    step eps g 0 k x = pre eps g k x := sync_off _

theorem ordered_native (eps g l : ℝ) (k : Wells 3) (x : State 3) (i : ZMod 3) :
    let v := pre eps g k x
    step eps g l k x i =
      turn (v i) (3*l*(order 3 v * conj (phases 3 v i)).im) := by
  rw [step,sync,kick_order]

end TriOctagon.Harmonics
