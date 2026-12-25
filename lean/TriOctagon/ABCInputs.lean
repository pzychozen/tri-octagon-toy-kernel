module

public import TriOctagon.ABCChart

/-! Inputs to the divided residual in the normalization of ABC §4. -/
@[expose] public section
namespace TriOctagon.ABC
open FlipArithmetic

structure Params (α : Type) where
  u : Site → α
  M : Site → Site → α
  JR : Site → Site → α
  V : Bool → Site → α
  ve : Site → α
  vp : Site → α
  perp : Bool → α
  lc : α
  ep : α

def Params.map {α β : Type} (f : α → β) (p : Params α) : Params β where
  u i := f (p.u i)
  M i j := f (p.M i j)
  JR i j := f (p.JR i j)
  V k i := f (p.V k i)
  ve i := f (p.ve i)
  vp i := f (p.vp i)
  perp k := f (p.perp k)
  lc := f p.lc
  ep := f p.ep

open FlipJet in
def inputs : Params E where
  u := FlipJet.u
  M i j := if i = j then diag i + g else g
  JR i j := if i = j then 1 - d i + g else g
  V := basisE
  ve := η
  vp i := v₂ i * q₁ - v₁ i * q₂
  perp k := if k then q₁ else -q₂
  lc := critical
  ep := eps

noncomputable def params (u : U) : Params ℝ := inputs.map (val u)

end TriOctagon.ABC
