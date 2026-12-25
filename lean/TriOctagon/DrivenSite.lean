module

public import TriOctagon.ExchangeWork
public import TriOctagon.SlabUnique

/-! A dissipative site and its reflected signal on a single slab. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped RealInnerProductSpace NNReal Interval

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {h : ℝ}

abbrev Trace (h : ℝ) (V : Type*) [NormedAddCommGroup V] :=
  Lp V 2 (volume.restrict (Ioc (0:ℝ) h))

structure Site (E V : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  U : ℝ → E ≃ₗᵢ[ℝ] E
  J : E → E
  P : E →L[ℝ] V
  free : Mild.Free U
  port : Mild.Port J

namespace Site
variable (d : Site E V)

def drift (t : ℝ) (x : E) : E :=
  d.U (-t) (d.J (d.U t x) - d.P.adjoint (d.P (d.U t x)))

def addIn (t : ℝ) (b : V) : E :=
  d.U (-t) (Real.sqrt 2 • d.P.adjoint b)

def reflect (t : ℝ) (x : E) (b : V) : V :=
  Real.sqrt 2 • d.P (d.U t x) - b

theorem balance (t : ℝ) (x : E) (b : V) :
    2*⟪x,d.drift t x + d.addIn t b⟫ = ‖b‖^2 - ‖d.reflect t x b‖^2 := by
  rw [drift,addIn,reflect,← map_add,← (d.U t).inner_map_map,d.free.add,add_neg_cancel,
    d.free.zero,inner_add_right,inner_sub_right,d.port.work,adjoint_inner_right,
    real_inner_self_eq_norm_sq,real_inner_smul_right,adjoint_inner_right,norm_sub_sq_real,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Real.sq_sqrt (by norm_num)]
  ring

theorem regular : Slab.Regular d.drift := by
  let A := d.P.adjoint.comp d.P
  refine ⟨d.free.joint.comp (continuous_fst.neg.prodMk
    ((d.port.cont.comp d.free.joint).sub (A.continuous.comp d.free.joint))),?_⟩
  intro r hr
  obtain ⟨K,L,hk,hl⟩ := d.port.bounds r hr
  have h' := hk.sub A.lipschitzWith.lipschitzOnWith
  refine ⟨K+‖A‖₊,L+‖A‖₊*r.toNNReal,fun t => ⟨?_,?_⟩⟩
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [drift,drift,(d.U (-t)).isometry.dist_eq]
    have h₁ : ‖d.U t x‖ ≤ r := by rw [LinearIsometryEquiv.norm_map]; exact hx
    have h₂ : ‖d.U t y‖ ≤ r := by rw [LinearIsometryEquiv.norm_map]; exact hy
    simpa only [A,comp_apply,(d.U t).isometry.dist_eq] using h'.dist_le_mul (d.U t x) h₁ (d.U t y) h₂
  · intro x hx
    have h₁ : ‖d.U t x‖ ≤ r := by rw [LinearIsometryEquiv.norm_map]; exact hx
    rw [drift,LinearIsometryEquiv.norm_map,NNReal.coe_add,NNReal.coe_mul,
      Real.coe_toNNReal r hr.le]
    exact (norm_sub_le _ _).trans (add_le_add (hl _ h₁)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))))

theorem incoming_integrable (b : Trace h V) :
    IntegrableOn (fun t => d.addIn t (b t)) (Ioc 0 h) := by
  have hme := (Lp.memLp b).aestronglyMeasurable
  have ha : Integrable (fun t => Real.sqrt 2 • d.P.adjoint (b t))
      (volume.restrict (Ioc 0 h)) :=
    (d.P.adjoint.integrable_comp ((Lp.memLp b).integrable (by norm_num))).smul _
  exact ha.norm.mono' (d.free.joint.comp_aestronglyMeasurable
    (continuous_id.neg.aestronglyMeasurable.prodMk ha.aestronglyMeasurable))
      (Eventually.of_forall fun t => (LinearIsometryEquiv.norm_map _ _).le)

def forcing (b : Trace h V) : ℝ → E :=
  (Ioc 0 h).indicator (fun t => d.addIn t (b t))

def solve (x : E) (b : Trace h V) (g : ℝ → E) : Prop :=
  IntervalIntegrable g volume 0 h ∧
  ∀ t ∈ Icc (0:ℝ) h, g t = d.drift t (Slab.path x g 0 t) + d.forcing b t

theorem solve_exists (hh : 0 ≤ h) (x : E) (b : Trace h V) : ∃ g, d.solve x b g := by
  have hi : Integrable (d.forcing b) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (d.incoming_integrable b)
  have hj : IntervalIntegrable (fun t => ‖b t‖^2) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b))
  obtain ⟨g,hg,he,_⟩ := Slab.forced d.regular hh (fun _ => hi.intervalIntegrable)
    hj (fun _ => sq_nonneg _) (by
      filter_upwards with t ht y
      by_cases ht' : t ∈ Ioc (0:ℝ) h
      · rw [forcing,indicator_of_mem ht',balance]
        exact sub_le_self _ (sq_nonneg _)
      · rw [forcing,indicator_of_notMem ht']
        have he := d.balance t y 0
        simp only [addIn,map_zero,smul_zero,norm_zero] at he
        nlinarith [sq_nonneg (‖d.reflect t y 0‖),sq_nonneg (‖b t‖)]) x
  exact ⟨g,hg,he⟩

def signal (x : E) (g : ℝ → E) (t : ℝ) := Real.sqrt 2 • d.P (d.U t (Slab.path x g 0 t))

theorem send_signal {x : E} {b : Trace h V} {g : ℝ → E} (hh : 0 ≤ h) (hg : d.solve x b g) :
    MemLp (d.signal x g) 2 (volume.restrict (Ioc 0 h)) := by
  have hc := (Slab.path_ac x hg.1).continuousOn
  rw [uIcc_of_le hh] at hc
  have hq : ContinuousOn (d.signal x g) (Icc 0 h) :=
    continuousOn_const.smul (d.P.continuous.comp_continuousOn
      (d.free.joint.comp_continuousOn (continuousOn_id.prodMk hc)))
  exact (memLp_two_iff_integrable_sq_norm
    ((hq.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).mpr
      ((hq.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)

def Evolution (x : E) (b : Trace h V) (u : ℝ → E) (a : Trace h V) :=
  ∃ g, d.solve x b g ∧ (∀ t ∈ Icc (0:ℝ) h, u t = d.U t (Slab.path x g 0 t)) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) h), a t = Real.sqrt 2 • d.P (u t) - b t

theorem exists_evolution (hh : 0 ≤ h) (x : E) (b : Trace h V) :
    ∃ u a, d.Evolution x b u a := by
  obtain ⟨g,hg⟩ := d.solve_exists hh x b
  have hq := (d.send_signal hh hg).sub (Lp.memLp b)
  exact ⟨fun t => d.U t (Slab.path x g 0 t),hq.toLp _,g,hg,fun _ _ => rfl,hq.coeFn_toLp⟩

theorem unique {x : E} {b a a' : Trace h V} {u v : ℝ → E} (hh : 0 ≤ h)
    (hu : d.Evolution x b u a) (hv : d.Evolution x b v a') :
    EqOn u v (Icc 0 h) ∧ a = a' := by
  obtain ⟨g,hg,he,ho⟩ := hu
  obtain ⟨g',hg',he',ho'⟩ := hv
  have hq := Slab.unique d.regular hh x hg.1 hg'.1 hg.2 hg'.2
  have h' : EqOn u v (Icc 0 h) := fun t ht => by rw [he t ht,he' t ht,hq ht]
  refine ⟨h',Lp.ext ?_⟩
  filter_upwards [ho,ho',ae_restrict_mem measurableSet_Ioc] with t ht h'₁ h'₂
  rw [ht,h'₁,h' (Ioc_subset_Icc_self h'₂)]

omit [CompleteSpace V] in
theorem trace_energy (b : Trace h V) : ‖b‖^2 = ∫ t in Ioc 0 h, ‖b t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem endpoint_work {x : E} {b a : Trace h V} {u : ℝ → E} (hh : 0 ≤ h)
    (hu : d.Evolution x b u a) : ‖u h‖^2 + ‖a‖^2 = ‖x‖^2 + ‖b‖^2 := by
  obtain ⟨g,hg,he,ho⟩ := hu
  rw [he h ⟨hh,le_rfl⟩,LinearIsometryEquiv.norm_map]
  have hw := Slab.work x hg.1
  rw [intervalIntegral.integral_of_le hh] at hw
  have hw' : ‖Slab.path x g 0 h‖^2 - ‖x‖^2 = ‖b‖^2 - ‖a‖^2 := by
    rw [hw,trace_energy b,trace_energy a,← integral_sub
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b))
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp a).aestronglyMeasurable).mp (Lp.memLp a))]
    apply integral_congr_ae
    filter_upwards [ho,ae_restrict_mem measurableSet_Ioc] with t ha ht
    rw [hg.2 t (Ioc_subset_Icc_self ht),forcing,indicator_of_mem ht, balance,ha,
      he t (Ioc_subset_Icc_self ht),reflect]
  linarith

end Site
end TriOctagon.Driven
