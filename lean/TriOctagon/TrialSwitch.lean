module

public import TriOctagon.CarrierSwitch
public import TriOctagon.Direction
public import TriOctagon.FourierDomain

/-! # Actual GM03 Fourier trial and neutral-copy comparison. -/

@[expose] public section
noncomputable section
namespace TriOctagon.CarrierSwitch
open PeriodicExchange Driven Readouts Stores FourierBox Set

def slots (x : Triad) : Six := WithLp.toLp 2
  ![(x 0).re,(x 1).re,(x 2).re,(x 0).im,(x 1).im,(x 2).im]

theorem moves {s : ℝ} (hs : s ∈ GravityBox.box) (l : ℝ) :
    slots (Direction.control s l) ≠ slots (path s) := by
  intro he
  have he' : Direction.control s l 1 = path s 1 :=
    Complex.ext (congrArg (fun x : Six => x 1) he) (congrArg (fun x : Six => x 4) he)
  have h := Direction.component hs l 1
  rw [he',sub_self,norm_zero] at h
  norm_num at h

variable {L : ℝ} [Fact (0 < L)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The exposed and matched-control displacements differ for the actual
Fourier preparation, even after fitting the unloaded storage exactly. -/
theorem fourier_trial {K : Waves L →ₗᵢ[ℝ] V} {c ε η g scale δ α β S s z W h l : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hS : 0 < S)
    (hs : s ∈ GravityBox.box) (hload : s ≠ 1) (hoff : residual 0 S (nextStore 1 s) z W = 0)
    {p r : Field L} {u : ℝ → Sample L} {b a : Trace h V}
    (hu : (sending K 0 c ε η g scale δ 0 0).Evolution
      (prepare α β (slots (Direction.control s l)) (fitted S β (nextStore 1 s)) p r)
      b u a)
    {t : ℝ} (ht : t ∈ Icc 0 h) :
    receiverStock (u t) = store S (nextStore 1 s) ∧
      nativeX α (u t) = slots (Direction.control s l) ∧
      nativeX α (u t) ≠ advance (slots (path s)) (slots (Direction.control s l)) z ∧
      ¬ Bearings.Admitted (path s) := by
  rw [off hu ht]
  have hq := unpack hα hβ (slots (Direction.control s l)) (fitted S β (nextStore 1 s)) p r
  refine ⟨fitted_stock hS hβ α (nextStore 1 s) (slots (Direction.control s l)) p r,
    hq.1,?_,?_⟩
  · change nativeX α (prepare α β (slots (Direction.control s l))
      (fitted S β (nextStore 1 s)) p r) ≠ _
    rw [hq.1]
    apply Ne.symm
    apply Accounting.uncoupled (moves hs l)
    rw [(Switch.doubling hoff).1]
    exact fun e => hload (by linarith)
  · simpa only [one_mul] using FourierDomain.path s 1

end TriOctagon.CarrierSwitch
