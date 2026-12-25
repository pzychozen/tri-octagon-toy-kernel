module

public import TriOctagon.ABCCycle
public import TriOctagon.ABCColumn

/-! Tangent to the genuine branch, normalized by its critical projection. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V)
open scoped ContDiff

variable {u : U} {s : ℝ → V}

def readLine (u : U) : V →L[ℝ] ℝ :=
  val u FlipJet.q₁ • ContinuousLinearMap.proj 3 + val u FlipJet.q₂ • ContinuousLinearMap.proj 4

theorem read_tangent (hu : Host u) : readLine u (tangent u) = 1 := by
  change projection u (tangent u) = 1
  norm_num [projection,tangent]
  linear_combination (FlipJet.eigensystem hu).1

theorem Germ.direction (hs : Germ u s) : HasDerivAt (stateAt u s) (tangent u) 0 := by
  have ha := hasDerivAt_id' (0:ℝ)
  have hd (i : I) := ((contDiffAt_pi.mp hs.smooth i).differentiableAt (by simp)).hasDerivAt
  have hr (i : I) := (ha.pow 2).mul ((hd i).mul_const (units i))
  have hz (i : I) : HasDerivAt (fun a => a^2 * unscale (s a) i) 0 0 := by
    simpa using! hr i
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hz 0
  · exact hz 1
  · exact hz 2
  · simpa using! ha.mul (((hz 3).mul_const (val u FlipJet.q₂)).const_sub (val u FlipJet.q₁))
  · simpa using! ha.mul (((hz 3).mul_const (val u FlipJet.q₁)).const_add (val u FlipJet.q₂))

theorem Germ.velocity (hs : Germ u s) :
    Tendsto (deriv (stateAt u s)) (𝓝 0) (𝓝 (tangent u)) := by
  rw [← hs.direction.deriv]
  exact ((hs.smooth_state.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y:=(1:ℝ)))).tendsto

theorem Germ.normal_tangent (hs : Germ u s) (hu : Host u) :
    ∀ᶠ a in 𝓝 (0:ℝ), readLine u (deriv (stateAt u s) a) = 1 := by
  have ht : (readLine u) ∘ (stateAt u s) = id := funext fun a => projection_arc hu a (s a)
  filter_upwards [(hs.smooth_state.of_le (m:=1) (by simp)).eventually (by simp)] with a ha
  have he := (readLine u).hasFDerivAt.comp_hasDerivAt a
    (ha.differentiableAt (by simp)).hasDerivAt
  rw [ht] at he
  exact he.unique (hasDerivAt_id _)

def stepScale (s : ℝ → V) (a : ℝ) := a * deriv (load s) a

theorem Germ.scale_zero (hs : Germ u s) : Tendsto (stepScale s) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (deriv (load s)) 0 :=
    (hs.smooth_load.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  simpa using! (continuousAt_id (x:=(0:ℝ))).tendsto.mul hc.tendsto

theorem Germ.scale_positive (hs : Germ u s) (hu : Host u) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < stepScale s a := by
  let r (a : ℝ) := ν (s a)
  have hc : ContinuousAt (deriv r) 0 :=
    (hs.smooth_nu.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have ht : ContinuousAt (fun a => 2*r a + a*deriv r a) 0 :=
    (continuousAt_const.mul hs.smooth_nu.continuousAt).add (continuousAt_id.mul hc)
  have hp : 0 < 2*r 0 + 0*deriv r 0 := by
    rw [zero_mul,add_zero]
    unfold r
    rw [hs.base]
    exact mul_pos (by norm_num) (centre_nu hu)
  filter_upwards [(ht.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds,
    ((hs.smooth_nu.of_le (m:=1) (by simp)).eventually (by simp)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with a ha hd he
  have h : 0 < a := he
  have hy : HasDerivAt r (deriv r a) a := (hd.differentiableAt (by simp)).hasDerivAt
  have hr : HasDerivAt (load s) (a*(2*r a + a*deriv r a)) a := by
    have hx := ((hasDerivAt_id' a).pow 2).mul hy
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] at hx
    rw [show a*(2*r a + a*deriv r a) = 2*a*r a + a^2*deriv r a by ring]
    exact hx
  rw [stepScale,hr.deriv]
  exact mul_pos h (mul_pos h ha)

end TriOctagon.ABC
