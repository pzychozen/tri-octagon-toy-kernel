module

public import TriOctagon.TubeAttraction
public import TriOctagon.TubeCheck

/-! CA04, combining all three interval calculations with the dynamics. -/
@[expose] public section
namespace TriOctagon.Tube
open ReturnBox ReturnData ReturnSurface Filter Topology

theorem checked : Record := ⟨derivative_cert,centre_cert,first_cert⟩

theorem return_map :
    ∃ a, Attracts block (region centre small) a ∧ Attracts block (region centre large) a ∧
      cycle (lift a) = lift a ∧
      (∀ x ∈ region centre large, Tendsto (fun n : ℕ => run (lift x) (800*n)) atTop (𝓝 (lift a))) ∧
      ∀ i : Fin 5, (∃ y ∈ region centre large, run (input i) 800 = lift y) ∧
        Tendsto (fun n : ℕ => run (input i) (800*n)) atTop (𝓝 (lift a)) := by
  obtain ⟨x,hx,hw⟩ := checked.common
  refine ⟨x,hx,hw,?_,fun y hy => ?_,fun i => ⟨?_,checked.recovered hw i⟩⟩
  · rw [checked.agrees hw.1,hw.2.1]
  · exact (checked.limit hw hy).congr'
      (Eventually.of_forall fun n => (blocks _ n).symm)
  · obtain ⟨y,hy,he⟩ := checked.arrival i
    have e := blocks (input i) 1
    rw [mul_one,Function.iterate_one] at e
    exact ⟨y,hy,e.trans he⟩

end TriOctagon.Tube
