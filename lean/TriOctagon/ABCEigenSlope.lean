module

public import TriOctagon.ABCTangent

/-! The tangent equation paired with a left eigenfunctional gives
the leading displacement of the actual one-step multiplier. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V)
variable {u : U} {s : ℝ → V}

theorem Germ.step_limit (hs : Germ u s) :
    Tendsto (fun a => stepScale s a / a^2) (𝓝[>] 0) (𝓝 (2 * ν (m2 u))) := by
  let r (a : ℝ) := ν (s a)
  have hc : ContinuousAt (deriv r) 0 :=
    (hs.smooth_nu.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have ht : ContinuousAt (fun a => 2*r a + a*deriv r a) 0 :=
    (continuousAt_const.mul hs.smooth_nu.continuousAt).add (continuousAt_id.mul hc)
  have hz : 2*r 0 + 0*deriv r 0 = 2*ν (m2 u) := by simp [r,hs.base]
  rw [← hz]
  apply (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [((hs.smooth_nu.of_le (m:=1) (by simp)).eventually (by simp)).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with a ha hp
  have h : 0 < a := hp
  have hy : HasDerivAt r (deriv r a) a := (ha.differentiableAt (by simp)).hasDerivAt
  have hr : HasDerivAt (load s) (a*(2*r a + a*deriv r a)) a := by
    have hx := ((hasDerivAt_id' a).pow 2).mul hy
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply] at hx
    rw [show a*(2*r a + a*deriv r a) = 2*a*r a + a^2*deriv r a by ring]
    exact hx
  rw [stepScale,hr.deriv]
  field_simp

theorem Germ.left_slope (hs : Germ u s) (hu : Host u) (fx : FlipJet.Mu u u = u)
    {l : ℝ → V →L[ℝ] ℝ} {r : ℝ → ℝ}
    (hl : Tendsto l (𝓝 0) (𝓝 (readLine u)))
    (he : ∀ᶠ a in 𝓝 (0:ℝ), ∀ v, l a (jac u (track u s a) v) = r a * l a v) :
    Tendsto (fun a => (r a - 1)/a^2) (𝓝[>] 0) (𝓝 (-2*val u FlipJet.c)) := by
  have hL := hl.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have app {w : ℝ → V} {x : V} (hw : Tendsto w (𝓝[>] 0) (𝓝 x)) :
      Tendsto (fun a => l a (w a)) (𝓝[>] 0) (𝓝 (readLine u x)) := by
    have hc : Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) := by fun_prop
    exact (hc.tendsto _).comp (hL.prodMk_nhds hw)
  have hd := app (hs.velocity.mono_left nhdsWithin_le_nhds)
  have hw := app (hs.response_limit hu fx)
  rw [read_tangent hu] at hd
  rw [map_smul,read_tangent hu,smul_eq_mul,mul_one] at hw
  have hq := (hs.step_limit.neg.mul hw).div hd one_ne_zero
  have hp := (gains hu).1
  have hz : -(2*ν (m2 u))*slope u/1 = -2*val u FlipJet.c := by
    have hm : ν (m2 u) = val u FlipJet.c / slope u := jet_scale u
    rw [hm,div_one]
    field_simp
  rw [hz] at hq
  apply hq.congr'
  filter_upwards [hs.tangent_identity hu fx,he.filter_mono nhdsWithin_le_nhds,
    hd.eventually_ne one_ne_zero,self_mem_nhdsWithin] with a hi h ha hp'
  have h' := h (deriv (stateAt u s) a)
  rw [hi,map_sub,map_smul,smul_eq_mul] at h'
  have hpos : 0 < a := hp'
  change -(stepScale s a/a^2)*l a (response u s a)/l a (deriv (stateAt u s) a) = _
  field_simp
  linear_combination h'

end TriOctagon.ABC
