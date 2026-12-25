module

public import TriOctagon.TubeBounds
public import TriOctagon.TubeStart

/-! Pass from the chart to the actual schedule, with no reset of the point. -/
@[expose] public section
namespace TriOctagon.Tube
open ReturnBox ReturnData ReturnSurface Fading Filter Topology
noncomputable section

theorem surface_step {m n : ℕ} {x : Plane} (h : safe m n x) :
    future m n (lift x) = lift (path m n x) := replay coordinate h

theorem chart_continuous : Continuous lift := by
  have e : lift = fun x : Plane =>
      ((↑(radius x * ReturnChart.C x.2) : ℂ) + ↑(radius x * ReturnChart.S x.2) * Complex.I,
        high x) := by
    funext x
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [lift,ReturnChart.chart]
  rw [e]
  unfold radius high ReturnChart.C ReturnChart.S
  fun_prop (disch := intro x; positivity)

theorem schedule (p : Point) (i m n : ℕ) (h : n+m ≤ 800) :
    future m n (run p (800*i+n)) = run p (800*i+(n+m)) := by
  induction m generalizing n with
  | zero => simp [future]
  | succ m ih =>
    have e : (800*i+n)%800 = n := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hu : advance (1/32) n (run p (800*i+n)) = run p (800*i+n+1) := by
      rw [run,e]
    rw [future,hu, Nat.add_assoc (800*i) n 1, ih (n+1) (by omega)]
    rw [show n+1+m = n+m.succ by omega]

theorem blocks (p : Point) (i : ℕ) : run p (800*i) = cycle^[i] p := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.mul_succ]
    simpa only [cycle,Nat.add_zero,Nat.zero_add] using (schedule p i 800 0 (by decide)).symm

structure Record : Prop where
  jacobian : Pass true slope 800 0 (seed wideC wideV)
  midpoint : Pass false near 800 0 (seed baseC baseV)
  launches : Pass false arrivals 799 1 (seed launchC launchV)

namespace Record
variable (h : Record)
include h

theorem evidence {r : Plane} (s : region centre r ⊆ region centre large) :
    Evidence block centre r defect topRow lowRow := by
  refine ⟨centre_output h.midpoint,⟨fun x => fderiv ℝ (fun y => (block y).1) x,
    fun x hx => (rows h.jacobian (s hx)).2.1⟩,⟨fun x => fderiv ℝ (fun y => (block y).2) x,
    fun x hx => (rows h.jacobian (s hx)).2.2⟩⟩

theorem maps {x : Plane} (hx : x ∈ region centre large) : block x ∈ region centre large := by
  have ht := h.evidence (r:=large) (Set.Subset.refl _)
  have hc := scales.1
  have ho : centre ∈ region centre large := by simp [region,large]
  obtain ⟨hu,hu',hv,hv'⟩ := hc.signs
  exact ⟨(inward ht.first hu hu' hc.first ht.residual.1 hx ho).le,
    (inward ht.second hv hv' hc.second ht.residual.2 hx ho).le⟩

theorem common : ∃ a, Attracts block (region centre small) a ∧ Attracts block (region centre large) a := by
  obtain ⟨x,hx⟩ := attraction scales.2 (h.evidence ReturnData.subset)
  obtain ⟨y,hy⟩ := attraction scales.1 (h.evidence (Set.Subset.refl _))
  have e := hy.2.2.1 x (ReturnData.subset hx.1) hx.2.1
  exact ⟨x,hx,e.symm ▸ hy⟩

theorem agrees {x : Plane} (hx : x ∈ region centre large) : cycle (lift x) = lift (block x) :=
  surface_step (rows h.jacobian hx).1

theorem iterates {x : Plane} (hx : x ∈ region centre large) (i : ℕ) :
    block^[i] x ∈ region centre large ∧ cycle^[i] (lift x) = lift (block^[i] x) := by
  induction i with
  | zero => exact ⟨hx,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.2,h.agrees ih.1]
    exact ⟨h.maps ih.1,rfl⟩

theorem arrival (i : Fin 5) : ∃ y ∈ region centre large, cycle (input i) = lift y := by
  obtain ⟨x,hx,hy,h₀⟩ := initial i
  obtain ⟨hs,ha⟩ := entered h.launches hx hy
  refine ⟨_,ha,?_⟩
  change future (799+1) 0 (input i) = _
  rw [future,h₀]
  exact surface_step hs

theorem limit {a x : Plane} (ha : Attracts block (region centre large) a)
    (hx : x ∈ region centre large) :
    Tendsto (fun n : ℕ => cycle^[n] (lift x)) atTop (𝓝 (lift a)) := by
  exact ((chart_continuous.tendsto a).comp (ha.2.2.2 _ hx)).congr'
    (Eventually.of_forall fun n => (h.iterates hx n).2.symm)

theorem recovered {a : Plane} (ha : Attracts block (region centre large) a) (i : Fin 5) :
    Tendsto (fun n : ℕ => run (input i) (800*n)) atTop (𝓝 (lift a)) := by
  obtain ⟨x,hx,he⟩ := h.arrival i
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact (h.limit ha hx).congr' (Eventually.of_forall fun n => by
    dsimp
    rw [blocks, Function.iterate_succ_apply, he])

end Record
end
end TriOctagon.Tube
