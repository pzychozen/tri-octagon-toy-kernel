module

public import TriOctagon.ABCRegular
public import TriOctagon.ABCInvert

/-! Stable directions of the reflected quotient at onset. Two moving
points separated by an exact power of amplitude recover the differential
of the unscaled map from the smooth extended residual. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology Asymptotics
open Strip (V reflect)

variable {u : U}

def H (u : U) (μ : ℝ) (z : V) := reflect (BranchChart.q (model u μ) z)
def L (u : U) := fderiv ℝ (H u 0) 0

private theorem strict_pair {g : ℝ × V → V} {p : ℝ × V}
    (hg : HasStrictFDerivAt g (fderiv ℝ g p) p)
    {X Y : ℝ → ℝ × V} (hx : Tendsto X (𝓝[>] 0) (𝓝 p))
    (hy : Tendsto Y (𝓝[>] 0) (𝓝 p))
    {d : ℝ → ℝ} (hd : ∀ a : ℝ, 0 < a → d a ≠ 0)
    {w : ℝ × V} (hw : ∀ a, X a - Y a = d a • w) (i : I) :
    Tendsto (fun a => (g (X a) i - g (Y a) i) / d a) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g p w i)) := by
  have hs := hg.isLittleO.comp_tendsto (hx.prodMk_nhds hy)
  have hb : (fun a => X a - Y a) =O[𝓝[>] 0] d := by
    refine (isBigOWith_of_le' (c:=‖w‖) _ fun a => ?_).isBigO
    simp [hw,norm_smul,mul_comm]
  have ht := (hs.trans_isBigO hb).tendsto_inv_smul_nhds_zero
  have he := (ht.apply_nhds i).add_const (fderiv ℝ g p w i)
  rw [Pi.zero_apply,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn := hd a ha
  simp only [Function.comp_apply,hw,map_smul,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  field_simp
  ring

private def param (u : U) (a : ℝ) (x : V) := (a^2*ν x,arcAt u a x)

private theorem param_limit (u : U) (x : V) :
    Tendsto (fun a : ℝ => param u a (m2 u + a • x)) (𝓝[>] 0) (𝓝 (0,0)) := by
  have he : param u 0 (m2 u + (0:ℝ) • x) = (0,0) := by
    refine Prod.ext (by simp [param]) ?_
    funext i
    fin_cases i <;> norm_num [param,arcAt]
  have hc : Continuous (fun a : ℝ => param u a (m2 u + a • x)) :=
    Continuous.prodMk (by unfold ν unscale; fun_prop)
      ((arc_smooth u).continuous.comp (f:=fun a : ℝ => (a,m2 u + a • x)) (by fun_prop))
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))

private theorem ext_limit
    (hd : ContDiffAt ℝ 1 (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    (x : V) (i : I) :
    Tendsto (fun a => (extended u a (m2 u + a • x) i - extended u a (m2 u) i) / a)
      (𝓝[>] 0) (𝓝 (limiting u (m2 u+x) i - limiting u (m2 u) i)) := by
  let g := fun p : ℝ × V => extended u p.1 p.2
  have hg : HasStrictFDerivAt g (fderiv ℝ g (0,m2 u)) (0,m2 u) :=
    hd.hasStrictFDerivAt (hd.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have hp : HasDerivAt (fun a : ℝ => ((0:ℝ),m2 u) + a • ((0:ℝ),x)) ((0:ℝ),x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const ((0:ℝ),x)).const_add ((0:ℝ),m2 u))
  have ht := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : fderiv ℝ g (0,m2 u) (0,x) = limiting u (m2 u+x) - limiting u (m2 u) := by
    apply ht.unique
    simp only [Function.comp_def,g,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_zero,add_zero,extended_zero,limiting_affine]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const
      (limiting u (m2 u+x) - limiting u (m2 u))).const_add (limiting u (m2 u)))
  have hs : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw := strict_pair hg (hs.prodMk_nhds (show Tendsto (fun a => m2 u + a • x) _ (𝓝 (m2 u))
      by simpa using (hs.smul_const x).const_add (m2 u)))
    (hs.prodMk_nhds tendsto_const_nhds) (d:=fun a => a) (fun _ ha => ha.ne')
    (w:=(0,x)) (by intro a; ext <;> simp) i
  rw [he] at hw
  exact hw

private theorem joint_linear (hu : Host u) (fx : FlipJet.Mu u u = u) :
    HasFDerivAt (H u 0) (L u) 0 ∧ ∀ v,
      L u v = reflect (fderiv ℝ (M2Series.joint u) (0,0) (0,v)) := by
  have hq := (M2Series.joint_analytic hu fx).differentiableAt.hasFDerivAt
  have hd := hq.comp (0:V) (ContinuousLinearMap.inr ℝ ℝ V).hasFDerivAt
  have he := reflect.hasFDerivAt.comp (0:V) hd
  change HasFDerivAt (H u 0) _ 0 at he
  refine ⟨he.differentiableAt.hasFDerivAt,fun v => ?_⟩
  rw [L,he.fderiv]
  rfl

theorem L_reflect (hu : Host u) (fx : FlipJet.Mu u u = u) (v : V) :
    L u (reflect v) = reflect (L u v) := by
  have h := (joint_linear hu fx).1
  have ht : HasFDerivAt (H u 0) (L u) (reflect 0) := by simpa using h
  have h₁ := ht.comp (0:V) reflect.hasFDerivAt
  have h₂ := reflect.hasFDerivAt.comp (0:V) h
  have h₃ : H u 0 ∘ reflect = reflect ∘ H u 0 := by
    funext z
    simp only [Function.comp_apply,H,BranchChart.equivariant]
  rw [h₃] at h₁
  exact DFunLike.congr_fun (h₁.unique h₂) v

private theorem matched (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hd : ContDiffAt ℝ 1 (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    (i : I) (x v : V)
    (he : ∀ a, param u a (m2 u + a • x) - param u a (m2 u) =
      a^(power i+1) • ((0:ℝ),v)) :
    L u v i = v i + (if i.val < 3 then (1:ℝ) else -1) *
      (limiting u (m2 u+x) i - limiting u (m2 u) i) := by
  have h₀ : Tendsto (fun a => param u a (m2 u)) (𝓝[>] 0) (𝓝 (0,0)) :=
    by simpa using param_limit u 0
  have hj := strict_pair (M2Series.joint_analytic hu fx).hasStrictFDerivAt
    (param_limit u x) h₀ (d:=fun a => a^(power i+1)) (fun a ha => pow_ne_zero _ ha.ne') he i
  have hq : fderiv ℝ (M2Series.joint u) (0,0) (0,v) i =
      limiting u (m2 u+x) i - limiting u (m2 u) i + reflect v i := by
    apply tendsto_nhds_unique hj
    apply ((ext_limit hd x i).add_const (reflect v i)).congr'
    filter_upwards [self_mem_nhdsWithin] with a ha
    have hn : 0 < a := ha
    have ht := congrArg Prod.snd (he a)
    change arcAt u a (m2 u + a • x) - arcAt u a (m2 u) = a^(power i+1) • v at ht
    have hr := congrArg (fun z => reflect z i) ht
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_succ] at hr
    simp only [extended,hn.ne',↓reduceIte,numeratorAt,M2Series.joint,param,model,pow_succ]
    field_simp
    linear_combination -hr
  rw [(joint_linear hu fx).2,BranchChart.reflect_coord,hq,BranchChart.reflect_coord]
  split <;> ring

private def rad_shift (v : V) : V := fun i =>
  if i.val < 3 then 2 * v i / units i else 0

private theorem rad_scale (v : V) (a : ℝ) (x : V) (i : I) :
    unscale (x+a • rad_shift v) i = unscale x i +
      a * (if i.val < 3 then 2*v i else 0) := by
  simp only [unscale,rad_shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  split
  · rw [div_mul_cancel₀ _ (units_pos i).ne']
  · ring

private theorem rad_secant (u : U) (v : V) (a : ℝ) :
    param u a (m2 u + a • rad_shift v) - param u a (m2 u) =
      a^(2+1) • ((0:ℝ),v+reflect v) := by
  refine Prod.ext ?_ ?_
  · norm_num [param,ν,rad_scale]
  · funext i
    fin_cases i <;> norm_num [param,arcAt,BranchChart.reflect_coord,rad_scale] <;> ring

private theorem rad_entry (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hd : ContDiffAt ℝ 1 (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    (v : V) (j : Site) :
    L u v (StripGraph.coord j) = (1 - val u (FlipJet.d j)) * v (StripGraph.coord j) +
        (1/5) * (v 0 + v 1 + v 2) := by
  have hj (i : Site) : (StripGraph.coord i).val < 3 := by
    unfold StripGraph.coord
    split_ifs <;> decide
  have he := matched hu fx hd (StripGraph.coord j) (rad_shift v) (v+reflect v)
    (by simpa only [power,ite_eq_left (hj j)] using rad_secant u v)
  have hm (x : V) : limiting u x (StripGraph.coord j) = radial u x j := by
    rcases (by decide : ∀ k : Site, k = 0 ∨ k = 1 ∨ k = 2) j with rfl | rfl | rfl
    · rfl
    · rw [show StripGraph.coord 1 = 1 by decide]; rfl
    · rw [show StripGraph.coord 2 = 2 by decide]; rfl
  have hr (i : Site) : realPart (m2 u + rad_shift v) i =
      realPart (m2 u) i + 2*v (StripGraph.coord i) := by
    simpa only [realPart,one_smul,one_mul,ite_eq_left (hj i)] using rad_scale v 1 (m2 u) (StripGraph.coord i)
  simp only [map_add,L_reflect hu fx,Pi.add_apply,BranchChart.reflect_coord,ite_eq_left (hj j),
    hm,radial,FlipJet.radialMap,FlipJet.sumR,hr,show StripGraph.coord 0 = 0 by decide,
    show StripGraph.coord 1 = 1 by decide,show StripGraph.coord 2 = 2 by decide] at he
  linear_combination he / 2

private theorem transverse_id (hu : Host u) {v : V} (hv : projection u v = 0) :
    (2 * transverse u v) * val u FlipJet.q₂ = -2*v 3 ∧ (2 * transverse u v) * val u FlipJet.q₁ = 2*v 4 := by
  have he := (FlipJet.eigensystem hu).1
  unfold transverse
  unfold projection at hv
  constructor
  · linear_combination -2 * v 3 * he + 2 * val u FlipJet.q₁ * hv
  · linear_combination 2 * v 4 * he - 2 * val u FlipJet.q₂ * hv

private def ang_shift (u : U) (v : V) : V := fun i =>
  if i = 3 then (2 * transverse u v) / units i else 0

private theorem ang_scale (u : U) (v : V) (a : ℝ) (x : V) (i : I) :
    unscale (x+a • ang_shift u v) i = unscale x i +
      a * (if i = 3 then (2 * transverse u v) else 0) := by
  simp only [unscale,ang_shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  split
  · rw [div_mul_cancel₀ _ (units_pos i).ne']
  · ring

private theorem ang_secant (hu : Host u) {v : V} (hv : projection u v = 0) (a : ℝ) :
    param u a (m2 u + a • ang_shift u v) - param u a (m2 u) =
      a^(3+1) • ((0:ℝ),v-reflect v) := by
  obtain ⟨h₁,h₂⟩ := transverse_id hu hv
  refine Prod.ext ?_ ?_
  · norm_num [param,ν,ang_scale]
  · funext i
    fin_cases i <;> norm_num [param,arcAt,BranchChart.reflect_coord,ang_scale]
    · linear_combination -a^4 * h₁
    · linear_combination a^4 * h₂

private theorem angular_entries (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hd : ContDiffAt ℝ 1 (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u))
    {v : V} (hv : projection u v = 0) :
    L u v 3 = (val u FlipJet.m₂ / val u FlipJet.m₁) * v 3 ∧
    L u v 4 = (val u FlipJet.m₂ / val u FlipJet.m₁) * v 4 := by
  have e₃ := matched hu fx hd 3 (ang_shift u v) (v-reflect v) (ang_secant hu hv)
  have e₄ := matched hu fx hd 4 (ang_shift u v) (v-reflect v) (ang_secant hu hv)
  have hr : realPart (m2 u + ang_shift u v) = realPart (m2 u) := by
    funext j
    have hj : StripGraph.coord j ≠ 3 := by
      unfold StripGraph.coord
      split_ifs <;> decide
    simpa only [realPart,one_smul,one_mul,ite_eq_right hj,add_zero]
      using ang_scale u v 1 (m2 u) (StripGraph.coord j)
  have hs (b) : source u (m2 u + ang_shift u v) b = source u (m2 u) b := by
    rw [source,source,hr]
  have hs₃ := ang_scale u v 1 (m2 u) 3
  have hs₄ := ang_scale u v 1 (m2 u) 4
  norm_num at hs₃ hs₄
  rw [map_sub,L_reflect hu fx] at e₃ e₄
  norm_num [BranchChart.reflect_coord,limiting,hs,hs₃,hs₄] at e₃ e₄
  obtain ⟨h₁,h₂⟩ := transverse_id hu hv
  unfold gap at e₃ e₄
  constructor
  · linear_combination e₃ / 2 + (1-val u FlipJet.m₂ / val u FlipJet.m₁) / 2 * h₁
  · linear_combination e₄ / 2 - (1-val u FlipJet.m₂ / val u FlipJet.m₁) / 2 * h₂

theorem stable_origin (hu : Host u) (fx : FlipJet.Mu u u = u)
    (hd : ContDiffAt ℝ 1 (fun p : ℝ × V => extended u p.1 p.2) (0,m2 u)) :
    ∀ v : V, projection u v = 0 → projection u (L u v) = 0 ∧ ‖L u v‖ ≤ (9/10:ℝ)*‖v‖ := by
  intro v hv
  obtain ⟨e₃,e₄⟩ := angular_entries hu fx hd hv
  constructor
  · unfold projection at hv ⊢
    rw [e₃,e₄]
    linear_combination (val u FlipJet.m₂ / val u FlipJet.m₁) * hv
  have h (i : I) : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  have hr (j : Site) : ‖L u v (StripGraph.coord j)‖ ≤ 9/10 * ‖v‖ := by
    obtain ⟨hl,hh⟩ := FlipJet.d_bounds hu j
    have hs := abs_le.mp (h (StripGraph.coord j))
    have hp := sub_nonneg.mpr hh.le
    have hm : (1-val u (FlipJet.d j))*‖v‖ ≤ 1/10 * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) (norm_nonneg _)
    rw [Real.norm_eq_abs,rad_entry hu fx hd,abs_le]
    constructor <;> linarith only [hm,mul_le_mul_of_nonneg_left hs.1 hp,
      mul_le_mul_of_nonneg_left hs.2 hp,abs_le.mp (h 0),abs_le.mp (h 1),abs_le.mp (h 2),
      norm_nonneg v]
  have hq : |val u FlipJet.m₂ / val u FlipJet.m₁| ≤ 9/10 := by
    have hp := (FlipJet.order hu).1
    have h₁ := hp.trans (FlipJet.order hu).2.1
    have hl := (bound hu FlipJet.spectrum.1).1
    have hh := (bound hu FlipJet.spectrum.2.1).2
    norm_num at hl hh
    rw [abs_of_pos (div_pos hp h₁),div_le_iff₀ h₁]
    linarith only [hl,hh]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rcases (by decide : ∀ j : I, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) i with
    rfl | rfl | rfl | rfl | rfl
  · exact hr 0
  · simpa only [show StripGraph.coord 1 = 1 by decide] using hr 1
  · simpa only [show StripGraph.coord 2 = 2 by decide] using hr 2
  · rw [Real.norm_eq_abs,e₃,abs_mul]
    exact mul_le_mul hq (h 3) (abs_nonneg _) (by norm_num)
  · rw [Real.norm_eq_abs,e₄,abs_mul]
    exact mul_le_mul hq (h 4) (abs_nonneg _) (by norm_num)

end TriOctagon.ABC
