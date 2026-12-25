module

public import TriOctagon.ChannelBalance

/-! Recenter the pending histories into remaining travel time. -/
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

variable (d : Delay (Future μ A) (Trace h V))

def motion (u : Future μ A) (a : Trace h V) (t : ℝ) : Whole μ A :=
  translate (measurable_const (a:=-t)) (pending d u a t).val

theorem motion_norm (u : Future μ A) (a : Trace h V) (t : ℝ) :
    ‖motion d u a t‖ = ‖pending d u a t‖ := (translate _).norm_map _

theorem motion_ae (u : Future μ A) (a : Trace h V) (t : ℝ) :
    ∀ᵐ z ∂μ.prod volume, motion d u a t z = (pending d u a t).val (z.1,z.2+t) := by
  filter_upwards [translated (measurable_const (a:=-t)) (pending d u a t).val] with z hz
  simpa [motion] using hz

theorem motion_start (u : Future μ A) (a : Trace h V) :
    motion d u a 0 = u.val := by
  have he (b : Trace h V) : cut b 0 = 0 := by
    apply Lp.ext
    filter_upwards [cut_ae b 0,Lp.coeFn_zero V 2 (volume.restrict (Ioc (0:ℝ) h))] with r hr hr'
    rw [hr,hr']
    simp
  have hf : d.feed 0 = 0 := by
    change d.split.symm 0 = 0
    rw [map_zero]
  apply Lp.ext
  filter_upwards [motion_ae d u a 0] with z hz
  simpa [pending,he,hf] using hz

theorem motion_end (f : First μ A (Trace h V) h) (hh : 0 < h)
    (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) (u : Future μ A) (a : Trace h V) :
    let r := geometry f hh ht hd
    motion r u a h = (r.advance u a).val := by
  intro r
  have he : pending r u a h = r.shift (r.advance u a) := by
    rw [pending,cut_all,cut_all,← r.reassemble u a,add_sub_cancel_left]
  have hs (x : Future μ A) : r.shift x = wait hh x := charts_shift f hh x
  rw [motion,he,hs]
  change translate (measurable_const (a:=-h))
    (translate (measurable_const (a:=h)) (r.advance u a).val) = _
  rw [translate_comp]
  apply Lp.ext
  filter_upwards [translated ((measurable_const (a:=-h)).add (measurable_const (a:=h)))
    (r.advance u a).val] with z hz
  simpa using hz

variable [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [(μ.prod (volume : Measure ℝ)).InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure (μ.prod (volume : Measure ℝ))]

theorem motion_continuous (u : Future μ A) (a : Trace h V) (hh : 0 < h) :
    ContinuousOn (motion d u a) (Icc 0 h) := by
  let g : ℝ → C(X × ℝ,X × ℝ) := fun s => ⟨fun z => (z.1,z.2- -s), by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.fst.prodMk (continuous_snd.snd.sub continuous_fst.neg)
  exact (continuous_subtypeVal.comp_continuousOn (pending_continuous d u a hh)).compMeasurePreservingLp
    hg.continuousOn (fun t => shear μ (measurable_const (a:=-t))) (by simp)

/-- A Fubini chart respects clipping in the time coordinate. -/
def LocalChart (f : First μ A (Trace h V) h) :=
  ∀ (a : Trace h V) (t : ℝ), t ∈ Icc 0 h → ∀ᵐ z ∂μ.prod volume,
    (f.put (cut a t)).val z = if z.2 ≤ t then (f.put a).val z else 0

omit [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [(μ.prod (volume : Measure ℝ)).InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure (μ.prod (volume : Measure ℝ))] in
theorem scheduled (f : First μ A (Trace h V) h) (hf : LocalChart f) (hh : 0 < h)
    (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) (u : Future μ A) (a : Trace h V)
    (hst : t ∈ Icc 0 h) :
    let r := geometry f hh ht hd
    ∀ᵐ z ∂μ.prod volume, (pending r u a t).val z =
      (if z.2 ≤ t then 0 else u.val z) +
      (if z.2-θ z.1 ≤ t then (f.put a).val (z.1,z.2-θ z.1) else 0) := by
  intro r
  have he (b : Trace h V) : r.feed b = f.put b := by
    change f.put b + wait hh 0 = _
    rw [map_zero,add_zero]
  let w := (r.split u).snd
  have hu : f.put (r.head u) + wait hh w = u := r.split.symm_apply_apply u
  have hue : ∀ᵐ z ∂μ.prod volume, z.2 ≤ t → (f.put (r.head u)).val z = u.val z := by
    filter_upwards [Lp.coeFn_add (f.put (r.head u)).val (wait hh w).val,
      delayed (measurable_const (a:=h)) w] with z hz hw hs
    change (f.put (r.head u) + wait hh w).val z =
      (f.put (r.head u)).val z + (wait hh w).val z at hz
    have hw' : (wait hh w).val z = 0 := hw (hs.trans hst.2)
    rw [hu,hw',add_zero] at hz
    exact hz.symm
  rw [pending,he,he]
  let m := translate ht (f.put (cut a t)).val
  let b := f.put (cut (r.head u) t)
  change ∀ᵐ z ∂μ.prod volume, (u.val+m-b.val) z = _
  filter_upwards [Lp.coeFn_sub (u.val+m) b.val,Lp.coeFn_add u.val m,hue,
    hf (r.head u) t hst,translated ht (f.put (cut a t)).val,
    (shear μ ht).quasiMeasurePreserving.ae (hf a t hst)] with z hz ha he' hb hm hw
  change b.val z = _ at hb
  change m z = _ at hm
  change (f.put (cut a t)).val (z.1,z.2-θ z.1) =
    if z.2-θ z.1 ≤ t then (f.put a).val (z.1,z.2-θ z.1) else 0 at hw
  rw [hz,Pi.sub_apply,ha,Pi.add_apply,hm,hw,hb]
  by_cases q : z.2 ≤ t
  · rw [ite_eq_left q,ite_eq_left q,he' q]; abel
  · rw [ite_eq_right q,ite_eq_right q,sub_zero]

omit [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [(μ.prod (volume : Measure ℝ)).InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure (μ.prod (volume : Measure ℝ))] in
theorem characteristic (f : First μ A (Trace h V) h) (hf : LocalChart f) (hh : 0 < h)
    (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) (u : Future μ A) (a : Trace h V)
    (hst : t ∈ Icc 0 h) :
    ∀ᵐ z ∂μ.prod volume, motion (geometry f hh ht hd) u a t z =
      (if z.2 ≤ 0 then 0 else u.val (z.1,z.2+t)) +
      (if z.2 ≤ θ z.1 then (f.put a).val (z.1,z.2+t-θ z.1) else 0) := by
  filter_upwards [motion_ae (geometry f hh ht hd) u a t,
    (shear μ (measurable_const (a:=-t))).quasiMeasurePreserving.ae
      (scheduled f hf hh ht hd u a hst)] with z hz ha
  rw [hz]
  simp only [sub_neg_eq_add,add_le_iff_nonpos_left,sub_le_iff_le_add,
    add_le_add_iff_right,add_comm t (θ z.1)] at ha
  exact ha

omit [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [(μ.prod (volume : Measure ℝ)).InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure (μ.prod (volume : Measure ℝ))] in
theorem remains_in_line (f : First μ A (Trace h V) h) (hf : LocalChart f) (hh : 0 < h)
    (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) (u : Future μ A) (a : Trace h V)
    (hu : due θ u.val) (hst : t ∈ Icc 0 h) :
    ∀ᵐ z ∂μ.prod volume, z.2 ∉ Ioc 0 (θ z.1) → motion (geometry f hh ht hd) u a t z = 0 := by
  have hneg := (show quiet (fun _ => 0) (f.put a).val from (f.put a).property)
  have hme : Measurable (fun x => θ x - t) := ht.sub measurable_const
  filter_upwards [characteristic f hf hh ht hd u a hst,
    (shear μ (measurable_const (a:=-t))).quasiMeasurePreserving.ae hu,
    (shear μ hme).quasiMeasurePreserving.ae hneg] with z hz hx hy ho
  rw [hz]
  by_cases h₀ : z.2 ≤ 0
  · have hm : (f.put a).val (z.1,z.2-(θ z.1-t)) = 0 :=
      hy (show z.2-(θ z.1-t) ≤ 0 by linarith [hd z.1,hst.2])
    rw [ite_eq_left h₀,ite_eq_left (h₀.trans (hh.le.trans (hd z.1))),
      show z.2+t-θ z.1 = z.2-(θ z.1-t) by ring,hm,add_zero]
  · have hb : θ z.1 < z.2 := lt_of_not_ge (fun h' => ho ⟨not_le.mp h₀,h'⟩)
    have hm : u.val (z.1,z.2- -t) = 0 := hx (show θ z.1 < z.2- -t by linarith [hst.1])
    rw [sub_neg_eq_add] at hm
    rw [ite_eq_right h₀,ite_eq_right (not_le.mpr hb),hm,add_zero]

end TriOctagon.Driven.Channel
