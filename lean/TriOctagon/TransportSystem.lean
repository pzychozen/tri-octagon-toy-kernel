module

public import TriOctagon.SpatialReceiver

/-! Specialization to the two-port exchange, finite measured geometry,
and a travel time given by the supplied separation divided by speed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Driven.TransportSystem
open MeasureTheory Filter Set TopologicalSpace PeriodicExchange Channel SpatialJoin
open scoped RealInnerProductSpace

variable {L : ℝ} [Fact (0 < L)] {X : Type*} [MeasurableSpace X]
  [MeasurableSpace.CountablyGenerated X] {ν : Measure X} [IsFiniteMeasure ν]


abbrev arc (L : ℝ) [Fact (0 < L)] := (volume : Measure (AddCircle L))
abbrev labels (L : ℝ) [Fact (0 < L)] (ν : Measure X) := (arc L).prod ν
abbrev Pack (L : ℝ) [Fact (0 < L)] (ν : Measure X) :=
  Node (Sample L) (Outputs ν) (Future (labels L ν) Two)

variable (g : Data (AddCircle L) X) (speed : ℝ)

def travel (z : AddCircle L × X) := g.separation z / speed
def width := g.δ / speed

omit [MeasurableSpace.CountablyGenerated X] [Fact (0 < L)] in
theorem travel_meas : Measurable (travel g speed) := g.sep_meas.div_const _

omit [MeasurableSpace.CountablyGenerated X] [Fact (0 < L)] in
theorem minimum (hs : 0 < speed) (z : AddCircle L × X) :
    width g speed ≤ travel g speed z := div_le_div_of_nonneg_right (g.clearance z) hs.le

def wires (ν : Measure X) [IsFiniteMeasure ν] (hs : 0 < speed) :=
  geometry (Charts.first (labels L ν) Two (width g speed)) (div_pos g.δpos hs)
    (travel_meas g speed) (minimum g speed hs)

def Prepared (q : Pack L ν) :=
  due (travel g speed) q.plus.val ∧ due (travel g speed) q.minus.val

theorem admissible (hs : 0 < speed) (q : Pack L ν) :
    Valid (wires g speed ν hs) q ↔ Prepared g speed q :=
  and_congr (startup _ _ _ _ _) (startup _ _ _ _ _)

/-- No free-group, abstract delay, trace chart, or port-map hypotheses.
The geometry data already include the positive clearance and unit tangent. -/
theorem evolution (hs : 0 < speed) (hm : 0 < ν.real univ)
    (κ c ε η gain scale δ n m β : ℝ) (q : Pack L ν) (hq : Prepared g speed q) :
    ∃! f, Run (sending ((J (μ:=arc L) hm).comp (decode L)) κ c ε η gain scale δ n m)
      (receiving (g.C (arc L) ν) β) (wires g speed ν hs) q f ∧
      ∀ k, Prepared g speed (f k) ∧ total (f k) = total q := by
  have hx := (admissible g speed hs q).mpr hq
  obtain ⟨f,⟨hf,he⟩,hu⟩ := coupled (div_pos g.δpos hs) (wires g speed ν hs)
    (J (μ:=arc L) hm) (g.C (arc L) ν) κ c ε η gain scale δ n m β q hx
  exact ⟨f,⟨hf,fun k => ⟨(admissible g speed hs _).mp (he k).1,(he k).2⟩⟩,
    fun w hw => hu w ⟨hw.1,fun k => ⟨(admissible g speed hs _).mpr (hw.2 k).1,
      (hw.2 k).2⟩⟩⟩

theorem in_transit (hs : 0 < speed) (u : Future (labels L ν) Two)
    (hu : due (travel g speed) u.val)
    (a : Trace (width g speed) (Lines (arc L) ν))
    {t : ℝ} (ht : t ∈ Icc 0 (width g speed)) :
    ∀ᵐ z ∂(labels L ν).prod volume, z.2 ∉ Ioc 0 (travel g speed z.1) →
      motion (wires g speed ν hs) u a t z = 0 :=
  remains_in_line _ Charts.local_chart (div_pos g.δpos hs) (travel_meas g speed)
    (minimum g speed hs) u a hu ht

end TriOctagon.Driven.TransportSystem
