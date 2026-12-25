module

public import TriOctagon.DrivenPath

/-! The global energy-space theorem on measured static geometry. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.TransportSystem
open MeasureTheory Filter Set TopologicalSpace PeriodicExchange Channel SpatialJoin
open scoped RealInnerProductSpace

variable {L : ℝ} [Fact (0 < L)] {X : Type*} [MeasurableSpace X]
  [TopologicalSpace X] [BorelSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [SigmaCompactSpace X] {ν : Measure X} [IsFiniteMeasure ν]

open Schedule
variable (g : Data (AddCircle L) X) (speed : ℝ)

abbrev Space (L : ℝ) [Fact (0 < L)] (ν : Measure X) :=
  Full (labels L ν) Two (Sample L) (Outputs ν)

def Occupied (q : Space L ν) :=
  ∀ᵐ z ∂(labels L ν).prod volume, z.2 ∉ Ioc 0 (travel g speed z.1) →
    q.2.1 z = 0 ∧ q.2.2 z = 0

/-- Global continuous evolution, uniqueness on the forward half-line,
two travelling states in the declared support and exact storage at all times.
All coefficients here use the energy coordinates of the linked systems. -/
theorem global_transport (hs : 0 < speed) (hm : 0 < ν.real univ)
    (κ c ε η gain scale δ n m β : ℝ) (q : Pack L ν) (hq : Prepared g speed q) :
    let near := sending ((J (μ:=arc L) hm).comp (decode L)) κ c ε η gain scale δ n m
    let far := receiving (g.C (arc L) ν) β
    let d := wires g speed ν hs
    ∃ w : ℝ → Space L ν, Follows near far d q w ∧ w 0 = state q ∧
      ContinuousOn w (Ici 0) ∧
      (∀ t, 0 ≤ t → energy (w t) = total q ∧ Occupied g speed (w t)) ∧
      ∀ w', Follows near far d q w' → EqOn w' w (Ici 0) := by
  intro near far d
  have hh : 0 < width g speed := div_pos g.δpos hs
  have hx : Valid d q := (admissible g speed hs q).mpr hq
  obtain ⟨w,hw,h₀,hc⟩ := full_path near far (Charts.first (labels L ν) Two (width g speed))
    hh (travel_meas g speed) (minimum g speed hs) q
  refine ⟨w,hw,h₀,hc,?_,fun w' hw' => follows_unique hh hw' hw⟩
  intro t hpos
  refine ⟨full_work hh hx hw hpos,?_⟩
  obtain ⟨f,hf,he⟩ := hw
  obtain ⟨k,s,hst,rfl⟩ := locate hh hpos
  obtain ⟨u,v,a,b,hu,hv,hk⟩ := he k
  have hfk := (admissible g speed hs _).mp (conserved hh hx hf k).1
  rw [hk s hst]
  filter_upwards [in_transit g speed hs (f k).plus hfk.1 a hst,
    in_transit g speed hs (f k).minus hfk.2 b hst] with z hz hz' ho
  exact ⟨hz ho,hz' ho⟩

end TriOctagon.Driven.TransportSystem
