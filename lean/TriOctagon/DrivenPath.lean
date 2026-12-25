module

public import TriOctagon.ScheduledPath

/-! One continuous forward path, constrained by the site equations,
the line characteristics, and conservation at every exchange time. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.Schedule
open MeasureTheory MeasureTheory.Measure Filter Set Channel

variable {X A V E Y : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {θ : X → ℝ} {h : ℝ}


abbrev Full (μ : Measure X) (A E Y : Type*) [NormedAddCommGroup A] :=
  (E × Y) × (Whole μ A × Whole μ A)

def energy (q : Full μ A E Y) := (‖q.1.1‖^2 + ‖q.1.2‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2)/2
def state (x : Node E Y (Future μ A)) : Full μ A E Y :=
  ((x.near,x.far),(x.plus.val,x.minus.val))

variable (near : Site E V) (far : Site Y V) (d : Delay (Future μ A) (Trace h V))

def interval (x : Node E Y (Future μ A)) (u : ℝ → E) (v : ℝ → Y) (a b : Trace h V)
    (t : ℝ) : Full μ A E Y :=
  ((u t,v t),(motion d x.plus a t,motion d x.minus b t))

def Follows (x : Node E Y (Future μ A)) (w : ℝ → Full μ A E Y) :=
  ∃ f, Run near far d x f ∧ ∀ n : ℕ,
    ∃ (u : ℝ → E) (v : ℝ → Y) (a b : Trace h V),
      near.Evolution (f n).near (d.head (f n).minus) u a ∧
      far.Evolution (f n).far (d.head (f n).plus) v b ∧
      ∀ t ∈ Icc 0 h, w (n*h+t) = interval d (f n) u v a b t

variable {near far d}

omit [SFinite μ] in
theorem initial_site {x : E} {b a : Trace h V} {u : ℝ → E} (hh : 0 < h)
    (hu : near.Evolution x b u a) : u 0 = x := by
  obtain ⟨g,hg,he,_⟩ := hu
  rw [he 0 ⟨le_rfl,hh.le⟩,near.free.zero]
  simp [Slab.path]

theorem follows_unique (hh : 0 < h) {x : Node E Y (Future μ A)}
    {w w' : ℝ → Full μ A E Y} (hw : Follows near far d x w)
    (hw' : Follows near far d x w') : EqOn w w' (Ici 0) := by
  obtain ⟨f,hf,h⟩ := hw
  obtain ⟨g,hg,h'⟩ := hw'
  have he : f = g := (global_steps near far d hh x).unique hf hg
  subst g
  intro s hs
  obtain ⟨n,t,ht,rfl⟩ := locate hh hs
  obtain ⟨u,v,a,b,hu,hv,he⟩ := h n
  obtain ⟨u',v',a',b',hu',hv',he'⟩ := h' n
  obtain ⟨hu'',rfl⟩ := near.unique hh.le hu hu'
  obtain ⟨hv'',rfl⟩ := far.unique hh.le hv hv'
  rw [he t ht,he' t ht,interval,interval,hu'' ht,hv'' ht]

theorem full_work (hh : 0 < h) {x : Node E Y (Future μ A)}
    {w : ℝ → Full μ A E Y} (hx : Valid d x) (hw : Follows near far d x w)
    {s : ℝ} (hs : 0 ≤ s) : energy (w s) = total x := by
  obtain ⟨f,hf,h⟩ := hw
  obtain ⟨n,t,ht,rfl⟩ := locate hh hs
  obtain ⟨u,v,a,b,hu,hv,he⟩ := h n
  obtain ⟨hn,hq⟩ := conserved hh hx hf n
  rw [he t ht,interval,energy]
  simp only [motion_norm]
  exact (within_storage d near far hn hu hv ht).trans hq

variable [TopologicalSpace X] [BorelSpace X] [R1Space X]
  [(μ.prod (volume : Measure ℝ)).InnerRegularCompactLTTop]
  [IsLocallyFiniteMeasure (μ.prod (volume : Measure ℝ))]

variable (near far)
theorem full_path (f : First μ A (Trace h V) h) (hh : 0 < h)
    (ht : Measurable θ) (hd : ∀ x, h ≤ θ x) (x : Node E Y (Future μ A)) :
    ∃ w, Follows near far (geometry f hh ht hd) x w ∧
      w 0 = state x ∧ ContinuousOn w (Ici 0) := by
  let d := geometry f hh ht hd
  obtain ⟨r,hr,_⟩ := global_steps near far d hh x
  have he := hr.2
  unfold Step at he
  choose u v a b hu hv he using he
  let chunks := fun n => interval d (r n) (u n) (v n) (a n) (b n)
  have start (n : ℕ) : chunks n 0 = state (r n) := by
    unfold chunks interval
    rw [motion_start,motion_start,initial_site hh (hu n),initial_site hh (hv n)]
    rfl
  have stitch (n : ℕ) : chunks n h = chunks (n+1) 0 := by
    rw [start,he n]
    unfold chunks interval
    rw [motion_end f hh ht hd,motion_end f hh ht hd]
    rfl
  have hc (n : ℕ) : ContinuousOn (chunks n) (Icc 0 h) :=
    (((near.regularity hh.le (hu n)).1.prodMk (far.regularity hh.le (hv n)).1).prodMk
      ((motion_continuous d _ _ hh).prodMk (motion_continuous d _ _ hh)))
  refine ⟨path h chunks,⟨r,hr,fun n =>
    ⟨u n,v n,a n,b n,hu n,hv n,fun t hz => at_slab chunks hh stitch n hz⟩⟩,
    ?_,continuous_path chunks hh stitch hc⟩
  simpa only [Nat.cast_zero,zero_mul,zero_add,start,hr.1] using
    at_slab chunks hh stitch 0 (r:=0) ⟨le_rfl,hh.le⟩

end TriOctagon.Driven.Schedule
