module

public import TriOctagon.EntranceReceipt

/-! A fresh interval proof for the original closed M3 trap. Reuse the integer
jet of the quotient map. Only U₊, the center and the weights are transcribed
inputs. The intermediate image and both derivative boxes are recomputed. -/
@[expose] public section
namespace TriOctagon.CaptureGrid
open StripGraph (Region jac rad Site)
open StripEndpoint Boxes
open EntranceReceipt (centers weights scale)

def region (a : Fin 5 → Box) : Region := ⟨a,endpoint.L⟩
def base : Region := region fun i => over (int (centers i)) scale
def trap : Region := region fun i => over ⟨(U i).1*S*1024,(U i).2*S*1024⟩ scale
def image (w : Region) : Region := region fun i => (jac w i).v
def mat (w : Region) : Strip.Box := fun i j => let d := (jac w i).d j; (d.lo,d.hi)
def row (b : Strip.Box) (i : Fin 5) : ℤ :=
  Strip.sum5 (fun j => Strip.magnitude (b i j) * weights j) (· + ·)
def pad (i : Fin 5) := row (mat trap) i * 1000001 / (10^6 * scale) + 1
def far : Region := region fun i => plus ((image base).X i) ⟨-pad i,pad i⟩
def twice := Strip.product (mat far) (mat trap)
def returned := image (image base)

def valid (w : Region) :=
  (∀ i : Site, (rad w i).ok = true ∧ 0 < (rad w i).v.lo) ∧
  ∀ i, (jac w i).ok = true
instance (w : Region) : Decidable (valid w) := by unfold valid; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem safe : valid base ∧ valid trap ∧ valid (image base) ∧ valid far := by
  decide +kernel

theorem sizes : ∀ i, 0 < weights i ∧
    10^6 * (centers i - (U i).1 * 1024) ≤ 1000001 * weights i ∧
    10^6 * ((U i).2 * 1024 - centers i) ≤ 1000001 * weights i ∧
    999 * weights i < 1000 * (centers i - (U i).1 * 1024) ∧
    999 * weights i < 1000 * ((U i).2 * 1024 - centers i) := by
  decide +kernel

theorem first : ∀ i, row (mat trap) i * 1000001 ≤ pad i * (10^6 * scale) := by
  decide +kernel

theorem second : ∀ i, 5000 * row twice i < 4789 * (weights i * (S*S)) := by
  decide +kernel

theorem error : ∀ i,
    30 * (centers i * S - (returned.X i).lo * scale) ≤ weights i * S ∧
    30 * ((returned.X i).hi * scale - centers i * S) ≤ weights i * S := by
  decide +kernel

end TriOctagon.CaptureGrid
