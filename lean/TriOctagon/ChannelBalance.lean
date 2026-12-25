module

public import TriOctagon.ChannelHistory

/-! Partial-slab states obtained by subtracting departures and scheduling
only those launches already made. The terminal line space is unchanged. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Channel
open MeasureTheory Filter Set PeriodicExchange
open scoped RealInnerProductSpace

variable {X A B : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable {θ : X → ℝ} {h : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {t : ℝ}

def cut (b : Trace h V) (t : ℝ) : Trace h V :=
  ((Lp.memLp b).indicator (measurableSet_Ioc (a:=(0:ℝ)) (b:=t)).nullMeasurableSet).toLp _

omit [InnerProductSpace ℝ V] in
theorem cut_ae (b : Trace h V) (t : ℝ) :
    ∀ᵐ s ∂volume.restrict (Ioc 0 h), cut b t s = (Ioc 0 t).indicator b s :=
  ((Lp.memLp b).indicator measurableSet_Ioc.nullMeasurableSet).coeFn_toLp

theorem cut_inner (b : Trace h V) {s : ℝ} (hs : s ∈ Icc 0 h) (ht : t ∈ Icc 0 h) :
    ⟪cut b s,cut b t⟫ = ∫ r in (0:ℝ)..min s t, ‖b r‖^2 := by
  have hsub : Ioc 0 (min s t) ⊆ Ioc 0 h := Ioc_subset_Ioc le_rfl ((min_le_left _ _).trans hs.2)
  rw [L2.inner_def,intervalIntegral.integral_of_le (le_min hs.1 ht.1),
    ← Set.inter_eq_self_of_subset_left hsub,← Measure.restrict_restrict measurableSet_Ioc]
  conv_rhs => rw [
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [cut_ae b s,cut_ae b t] with r hr hr'
  rw [hr,hr']
  by_cases a : r ∈ Ioc 0 s <;> by_cases d : r ∈ Ioc 0 t <;>
    simp [a,d,show r ∈ Ioc 0 (min s t) ↔ r ∈ Ioc 0 s ∧ r ∈ Ioc 0 t by
      simp only [mem_Ioc,le_min_iff];tauto]

theorem cut_energy (b : Trace h V) (ht : t ∈ Icc 0 h) :
    ‖cut b t‖^2 = ∫ r in (0:ℝ)..t, ‖b r‖^2 := by
  rw [← real_inner_self_eq_norm_sq,cut_inner b ht ht,min_self]

omit [InnerProductSpace ℝ V] in
theorem cut_all (b : Trace h V) : cut b h = b := by
  apply Lp.ext
  filter_upwards [cut_ae b h,ae_restrict_mem measurableSet_Ioc] with r hr hu
  rw [hr,indicator_of_mem hu]

theorem residual (b : Trace h V) (ht : t ∈ Icc 0 h) :
    ‖b-cut b t‖^2 = ‖b‖^2 - ‖cut b t‖^2 := by
  have he : ⟪b,cut b t⟫ = ‖cut b t‖^2 := by
    conv_lhs => lhs; rw [← cut_all b]
    rw [cut_inner b ⟨ht.1.trans ht.2,le_rfl⟩ ht,min_eq_right ht.2,cut_energy b ht]
  rw [norm_sub_sq_real,he]
  ring

variable (d : Delay B (Trace h V))

def pending (u : B) (a : Trace h V) (t : ℝ) : B :=
  u + d.lag (d.feed (cut a t)) - d.feed (cut (d.head u) t)

theorem pending_work {u : B} (hu : d.Valid u) (a : Trace h V) (ht : t ∈ Icc 0 h) :
    ‖pending d u a t‖^2 - ‖u‖^2 = ∫ s in (0:ℝ)..t, ‖a s‖^2 - ‖d.head u s‖^2 := by
  have he : d.split (pending d u a t) = WithLp.toLp 2
      (d.head u - cut (d.head u) t,d.advance u (cut a t)) := by
    rw [pending,map_sub,show d.split (d.feed (cut (d.head u) t)) =
      WithLp.toLp 2 (cut (d.head u) t,(0:B)) from d.split.apply_symm_apply _]
    change WithLp.toLp 2 (d.head (u+d.lag (d.feed (cut a t))) - cut (d.head u) t,
      d.advance u (cut a t) - 0) = _
    rw [d.no_lookahead,sub_zero]
  have hi (b : Trace h V) : IntervalIntegrable (fun s => ‖b s‖^2) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (IntegrableOn.mono_set
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b))
        (Ioc_subset_Ioc le_rfl ht.2))
  rw [← d.split.norm_map (pending d u a t),he,WithLp.prod_norm_sq_eq_of_L2,
    intervalIntegral.integral_sub (hi a) (hi (d.head u)),← cut_energy a ht,
    ← cut_energy (d.head u) ht]
  change ‖d.head u-cut (d.head u) t‖^2 + ‖d.advance u (cut a t)‖^2 - ‖u‖^2 = _
  rw [residual _ ht]
  linarith [d.advance_work hu (cut a t)]

theorem cut_continuous (b : Trace h V) (hh : 0 < h) : ContinuousOn (cut b) (Icc 0 h) := by
  let j := fun t => ∫ s in (0:ℝ)..t, ‖b s‖^2
  have hi : IntervalIntegrable (fun s => ‖b s‖^2) volume 0 h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hh.le).mpr
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp b).aestronglyMeasurable).mp (Lp.memLp b))
  have hj : ContinuousOn j (Icc 0 h) := by
    have he := (Slab.path_ac 0 hi).continuousOn
    rw [uIcc_of_le hh.le] at he
    exact he.congr (fun s _ => by simp [Slab.path,j])
  intro t ht
  have hmin : ContinuousOn (fun s => j (min s t)) (Icc 0 h) :=
    hj.comp (f:=fun s => min s t) (s:=Icc 0 h) (by fun_prop)
      (fun s hs => ⟨le_min hs.1 ht.1,(min_le_left _ _).trans hs.2⟩)
  have hc : ContinuousOn (fun s => dist (cut b s) (cut b t)) (Icc 0 h) := by
    refine ((hj.sub ((continuousOn_const (c:=(2:ℝ))).mul hmin)).add
      (continuousOn_const (c:=j t))).sqrt.congr ?_
    intro s hs
    dsimp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (cut b s - cut b t)),norm_sub_sq_real,
      cut_inner b hs ht,cut_energy b hs,cut_energy b ht]
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [ContinuousWithinAt] using (hc t ht))

theorem pending_continuous (u : B) (a : Trace h V) (hh : 0 < h) :
    ContinuousOn (pending d u a) (Icc 0 h) := by
  have hc : Continuous d.feed := d.split.symm.continuous.comp
    ((WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const))
  exact (continuousOn_const.add (d.lag.continuous.comp_continuousOn
      (hc.comp_continuousOn (cut_continuous a hh)))).sub
    (hc.comp_continuousOn (cut_continuous (d.head u) hh))

variable [CompleteSpace V]
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem within_storage (near : Site E V) (far : Site Y V) {x : Node E Y B}
    (hx : Valid d x) {u : ℝ → E} {v : ℝ → Y} {a w : Trace h V}
    (hu : near.Evolution x.near (d.head x.minus) u a)
    (hv : far.Evolution x.far (d.head x.plus) v w)
    (ht : t ∈ Icc 0 h) :
    total (⟨u t,v t,pending d x.plus a t,pending d x.minus w t⟩ : Node E Y B) = total x := by
  have hsub (b c : Trace h V) :
      (∫ s in (0:ℝ)..t, ‖b s‖^2 - ‖c s‖^2) =
      ‖cut b t‖^2 - ‖cut c t‖^2 := by
    have hi (q : Trace h V) : IntervalIntegrable (fun s => ‖q s‖^2) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
        (IntegrableOn.mono_set
          ((memLp_two_iff_integrable_sq_norm (Lp.memLp q).aestronglyMeasurable).mp (Lp.memLp q))
          (Ioc_subset_Ioc le_rfl ht.2))
    rw [intervalIntegral.integral_sub (hi b) (hi c),cut_energy b ht,cut_energy c ht]
  have hn := near.work_to hu ht
  have hf := far.work_to hv ht
  have hp := pending_work d hx.1 a ht
  have hm := pending_work d hx.2 w ht
  rw [hsub] at hn hf hp hm
  simp only [total]
  linarith

end TriOctagon.Driven.Channel
