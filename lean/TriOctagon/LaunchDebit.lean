module
public import TriOctagon.AccessFlow

@[expose] public section
noncomputable section
namespace TriOctagon.EmptyLaunch
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace
variable {L : ℝ} [Fact (0 < L)]

namespace Setup
variable (p : Setup L)

open Filter Topology Set

theorem nonzero {α φ : ℝ} (hα : 0 < α) (hφ : 0 < φ) (hπ : φ < π/12)
    (hx : p.x = √α • LaunchLaw.coherent φ) (hg : 0 < p.g*p.b) : 0 < ‖p.F 0‖ := by
  have he : p.X 0 = p.x := by rw [X,initial]; rfl
  have hs := sin_pos_of_pos_of_lt_pi hφ (by linarith [pi_pos])
  rw [F,he,hx,D,map_smul,map_smul,smul_apply,norm_smul,norm_smul]
  have ho : 0 < ‖registration p.g p.b p.δ (LaunchLaw.coherent φ) (LaunchLaw.coherent φ)‖^2 := by
    rw [LaunchLaw.norm_reg]
    have hz : LaunchLaw.Z (LaunchLaw.coherent φ) (LaunchLaw.coherent φ) = sin φ := by
      simp [LaunchLaw.Z,LaunchLaw.coherent]
    rw [hz]
    positivity
  rw [Real.norm_eq_abs]
  exact mul_pos (abs_pos.mpr (sqrt_pos.mpr hα).ne') (mul_pos (abs_pos.mpr (sqrt_pos.mpr hα).ne')
    ((norm_nonneg _).lt_of_ne (fun h => by rw [← h] at ho; norm_num at ho)))

def y (s : ℝ) := p.Y (p.U s)
def pay (s : ℝ) := debit p.B p.D p.n (p.v s)
def received (s : ℝ) := credit p.B p.k (p.v s)

theorem payment (s : ℝ) : p.pay s = p.n * ⟪p.F s,p.y s⟫ := by
  rw [y,U,p.matchY]; rfl

theorem launch_slope : HasDerivAt p.y (p.n • p.r^2 • p.F 0) 0 := by
  have he := p.Y.hasFDerivAt.comp_hasDerivAt 0 (p.actual 0).2
  have hz : p.A 0 = 0 := by simp [A]
  rw [p.start,hz,zero_add,map_smul,p.YI] at he
  exact he

theorem load_deriv (s : ℝ) :
    HasDerivAt (fun t => load (p.v t)) (p.k • p.y s) s := by
  have ht := site_deriv p.runs load (fun _ _ => rfl) s
  rw [feedback_eq,map_add,map_add] at ht
  rw [y,U,p.matchY]
  simpa only [zero_add,add_zero] using (show HasDerivAt (fun t => load (p.v t))
    ((0:Two) + p.k • p.Y (p.v s) + 0) s from ht)

theorem early (hf : 0 < ‖p.F 0‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < p.pay t ∧ 0 < receiverStock (p.v t) ∧ 0 < p.received t := by
  let u (t : ℝ) := t⁻¹ • p.y t
  let b := p.n • p.r^2 • p.F 0
  have hn := p.hn
  have hr := p.rp
  have hy : p.y 0 = 0 := by rw [y,p.start,map_zero]
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 b) := by
    have h := hasDerivAt_iff_tendsto_slope_zero.mp p.launch_slope
    simp only [zero_add,hy,sub_zero] at h
    exact h.mono_left (nhdsWithin_mono _ (fun s hs => (show (0:ℝ)<s from hs).ne'))
  have hb : 0 < ⟪b,b⟫ := by
    rw [real_inner_self_eq_norm_sq]
    unfold b
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    positivity
  have hp : 0 < ⟪p.F 0,b⟫ := by
    unfold b
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  have ht := (p.regular.continuous.continuousWithinAt.tendsto.inner hu).eventually
    (lt_mem_nhds hp)
  have hpair : ∀ᶠ z in (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)), 0 < ⟪u z.1,u z.2⟫ :=
    ((hu.comp tendsto_fst).inner (hu.comp tendsto_snd)).eventually (lt_mem_nhds hb)
  obtain ⟨r,hr',s,hs,hsub⟩ := mem_prod_iff.mp hpair
  obtain ⟨a,ha,har⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr'
  filter_upwards [ht,hs,Ioo_mem_nhdsGT ha] with t hpos hst hat
  have h0 := hat.1
  have hpay : 0 < p.pay t := by
    rw [p.payment]
    change 0 < ⟪p.F t,t⁻¹ • p.y t⟫ at hpos
    rw [real_inner_smul_right,inv_mul_eq_div] at hpos
    exact mul_pos hn ((div_pos_iff_of_pos_right h0).mp hpos)
  let f (x : ℝ) := ⟪load (p.v x),p.y t⟫
  have hd (x : ℝ) : HasDerivAt f ⟪p.k • p.y x,p.y t⟫ x := by
    simpa only [f,inner_zero_right,zero_add] using (p.load_deriv x).inner ℝ (hasDerivAt_const x (p.y t))
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f (fun x => ⟪p.k • p.y x,p.y t⟫)
    h0 hc.continuousOn (fun x _ => hd x)
  have hxy : 0 < ⟪x⁻¹ • p.y x,t⁻¹ • p.y t⟫ := hsub
    (show (x,t) ∈ r ×ˢ s from ⟨har ⟨hx.1,hx.2.trans hat.2⟩,hst⟩)
  rw [real_inner_smul_left,real_inner_smul_right,inv_mul_eq_div,inv_mul_eq_div] at hxy
  have hk := p.hk
  have hz : f 0 = 0 := by
    rw [show f 0 = ⟪load (p.v 0),p.y t⟫ from rfl,p.initial,
      show load (setCore p.x : Sample L) = 0 from rfl,inner_zero_left]
  rw [real_inner_smul_left,hz,sub_zero,sub_zero] at he
  have hf' : 0 < f t := (div_pos_iff_of_pos_right h0).mp (he ▸ mul_pos hk
    ((div_pos_iff_of_pos_right h0).mp ((div_pos_iff_of_pos_right hx.1).mp hxy)))
  have hl : load (p.v t) ≠ 0 := by
    intro hz
    unfold f at hf'
    rw [hz,inner_zero_left] at hf'
    exact lt_irrefl _ hf'
  refine ⟨hpay,div_pos (pow_pos (norm_pos_iff.mpr hl) 2) (by norm_num),?_⟩
  unfold f y U at hf'
  rw [p.matchY] at hf'
  exact mul_pos hk hf'

end Setup
end TriOctagon.EmptyLaunch
