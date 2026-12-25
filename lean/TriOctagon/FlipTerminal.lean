module

public import TriOctagon.FlipHost

/-! Produce the input data for the terminal strip directly from the M2 host. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FlipJet
open Strip StripGraph StripNewton StripCase Alternating Filter Topology
open FlipArithmetic (Host val)

theorem parameters {x : BranchChart.U} (hx : Host x) {μ : ℝ} (hμ : window μ) :
    Parameters (paper x (val x m₁) μ) := by
  refine ⟨fun i => convertBox (hx i) ?_,fun i => ?_,?_,?_,rfl⟩
  · exact (by decide +kernel : ∀ j : ZMod 3, (host j).lo*T ≤ (hostM2 j).1*Boxes.S ∧
      (hostM2 j).2*Boxes.S ≤ (host j).hi*T) i
  · simp only [well,paper]
    split_ifs <;> norm_num [Boxes.In,Boxes.S,Boxes.int,billion]
  · have hc := FlipArithmetic.bound hx spectrum.2.2.2.2
    rw [critical,FlipArithmetic.val_div,FlipArithmetic.val_add,FlipArithmetic.val_one,
      FlipArithmetic.val_div,FlipArithmetic.val_one,FlipArithmetic.val_nat] at hc
    norm_num [paper,lam,Boxes.In,billion,Boxes.S,one_div] at hc ⊢
    constructor <;> linarith only [hc.1,hc.2,hμ.1,hμ.2]
  · norm_num [paper,Boxes.In,Boxes.S,onsite,billion]

/-- This covers the terminal interval only. No connection to the local
center branch is assumed or inferred. -/
theorem terminal :
    ∃! x : BranchChart.U, Host x ∧ Mu x x = x ∧ ∀ μ : ℝ, window μ →
      let p := paper x (val x m₁) μ
      ∃! z : V, z ∈ domain ∧ BranchChart.q p z = reflect z ∧
        Exchanged p (input p z) ∧
        (∃ d : Strip.M, HasFDerivAt (BranchChart.q p ∘ BranchChart.q p) (J d) z ∧
          ‖changed d‖ < 9601/10000) ∧
        ∀ᶠ y in 𝓝 z, Tendsto (fun n : ℕ => (BranchChart.q p ∘ BranchChart.q p)^[n] y)
          atTop (𝓝 z) := by
  obtain ⟨x,⟨hx,fx⟩,hu⟩ := unique_host
  refine ⟨x,⟨hx,(host_model x).trans fx,?_⟩,?_⟩
  · intro μ hμ
    have hp := parameters hx hμ
    obtain ⟨z,⟨hz,he⟩,hz'⟩ := hp.existsUnique
    exact ⟨z,⟨hz,he,cycle hp hz he,derivative hp hz he,(hp.fullInput hz).attraction he⟩,
      fun y hy => hz' y ⟨hy.1,hy.2.1⟩⟩
  · rintro y ⟨hy,fy,_⟩
    exact hu y ⟨hy,(host_model y).symm.trans fy⟩

end TriOctagon.FlipJet
