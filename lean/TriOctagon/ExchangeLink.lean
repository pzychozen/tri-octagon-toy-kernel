module

public import TriOctagon.DelayQueue

/-! Solve both ends at each slab, transfer both reflected signals into
the travelling lines and prove conservation on the resulting infinite run. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven
open MeasureTheory Filter Topology Set ContinuousLinearMap
open scoped RealInnerProductSpace NNReal Interval

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {h : ℝ}


structure Node (E Y H : Type*) where
  near : E
  far : Y
  plus : H
  minus : H

variable {Y H : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

variable (near : Site E V) (far : Site Y V) (line : Delay H (Trace h V))

def Valid (x : Node E Y H) := line.Valid x.plus ∧ line.Valid x.minus

def total (x : Node E Y H) := (‖x.near‖^2 + ‖x.far‖^2 + ‖x.plus‖^2 + ‖x.minus‖^2)/2

def Step (x y : Node E Y H) :=
  ∃ (u : ℝ → E) (v : ℝ → Y) (a d : Trace h V),
    near.Evolution x.near (line.head x.minus) u a ∧
    far.Evolution x.far (line.head x.plus) v d ∧
    y = ⟨u h,v h,line.advance x.plus a,line.advance x.minus d⟩

theorem step_exists (hh : 0 ≤ h) (x : Node E Y H) : ∃ y, Step near far line x y := by
  obtain ⟨u,a,hu⟩ := near.exists_evolution hh x.near (line.head x.minus)
  obtain ⟨v,d,hv⟩ := far.exists_evolution hh x.far (line.head x.plus)
  exact ⟨_,u,v,a,d,hu,hv,rfl⟩

variable {near far line}

theorem step_unique (hh : 0 ≤ h) {x y z : Node E Y H}
    (hy : Step near far line x y) (hz : Step near far line x z) : y = z := by
  obtain ⟨u,v,a,d,hu,hv,rfl⟩ := hy
  obtain ⟨u',v',a',d',hu',hv',rfl⟩ := hz
  obtain ⟨h₁,rfl⟩ := near.unique hh hu hu'
  obtain ⟨h₂,rfl⟩ := far.unique hh hv hv'
  have hend : h ∈ Icc (0:ℝ) h := ⟨hh,le_rfl⟩
  rw [h₁ hend,h₂ hend]

theorem step_matched (hh : 0 ≤ h) {x y : Node E Y H}
    (hx : Valid line x) (hy : Step near far line x y) :
    Valid line y ∧ total y = total x := by
  obtain ⟨u,v,a,d,hu,hv,rfl⟩ := hy
  refine ⟨⟨line.advance_valid hx.1 a,line.advance_valid hx.2 d⟩,?_⟩
  simp only [total]
  linarith [near.endpoint_work hh hu,far.endpoint_work hh hv,
    line.advance_work hx.1 a,line.advance_work hx.2 d]

variable (near far line)
def Run (x : Node E Y H) (f : ℕ → Node E Y H) :=
  f 0 = x ∧ ∀ n, Step near far line (f n) (f (n+1))

theorem global_steps (hh : 0 < h) (x : Node E Y H) : ∃! f, Run near far line x f := by
  choose next hnext using step_exists near far line hh.le
  refine ⟨fun n => next^[n] x,⟨rfl,fun n => ?_⟩,?_⟩
  · dsimp only
    rw [Function.iterate_succ_apply']
    exact hnext _
  · intro g hg
    funext n
    induction n with
    | zero => exact hg.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step_unique hh.le (hg.2 n) (by rw [ih]; exact hnext _)

variable {near far line}
theorem conserved (hh : 0 < h) {x : Node E Y H} (hx : Valid line x)
    {f : ℕ → Node E Y H} (hf : Run near far line x f) (n : ℕ) :
    Valid line (f n) ∧ total (f n) = total x := by
  induction n with
  | zero => rw [hf.1]; exact ⟨hx,rfl⟩
  | succ n ih =>
    obtain ⟨hv,he⟩ := step_matched hh.le ih.1 (hf.2 n)
    exact ⟨hv,he.trans ih.2⟩

theorem histories {x : Node E Y H} {f : ℕ → Node E Y H} (hf : Run near far line x f) :
    ∃ (a d : ℕ → Trace h V), ∀ n : ℕ,
      (∃ u, near.Evolution (f n).near (line.head (f n).minus) u (a n) ∧
        u h = (f (n+1)).near) ∧
      (∃ v, far.Evolution (f n).far (line.head (f n).plus) v (d n) ∧
        v h = (f (n+1)).far) ∧
      line.history (fun k => line.head (f k).plus) n + line.shift^[n] (f n).plus =
        x.plus + line.lag (line.history a n) ∧
      line.history (fun k => line.head (f k).minus) n + line.shift^[n] (f n).minus =
        x.minus + line.lag (line.history d n) := by
  have hs := hf.2
  unfold Step at hs
  choose u v a d hu hv he using hs
  refine ⟨a,d,fun n => ⟨⟨u n,hu n,by rw [he n]⟩,⟨v n,hv n,by rw [he n]⟩,?_,?_⟩⟩
  · simpa only [hf.1] using line.history_eq a (fun i => (f i).plus)
      (fun k => by rw [he k]) n
  · simpa only [hf.1] using line.history_eq d (fun i => (f i).minus)
      (fun k => by rw [he k]) n

end TriOctagon.Driven
