module

public import TriOctagon.ABCFrame
public import TriOctagon.FlipHost

/-! The affine onset equation of ABC §5, using the M2 Taylor convention.
The imaginary cubic is affine in X. Its columns in X are the differences
between the unit and zero amplitude displacements (the Taylor input is
twice the displacement). We retain all columns at nonzero X - w/2. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic
open Strip (V)

def cubicVector (i : Site) := (FlipJet.gaugedImag FlipJet.w i).cub
def cubicCoord (b : Bool) := FlipJet.dot (FlipJet.basisE b) cubicVector
def onsetY := (FlipJet.q₂ * cubicCoord false - FlipJet.q₁ * cubicCoord true) /
  (1 - FlipJet.m₂ / FlipJet.m₁)
def onsetNu := FlipJet.c / (9 * FlipJet.m₁)
def jet : I → E := ![FlipJet.w 0 / 2,FlipJet.w 1 / 2,FlipJet.w 2 / 2,onsetY,onsetNu]
def m2 (u : U) : V := fun i => val u (jet i) / units i

def realPart (x : V) : U := fun i => unscale x (StripGraph.coord i)
def half (u : U) : U := fun i => val u (FlipJet.w i) / 2
def mixed (b : Bool) (j : Site) := FlipJet.dot (FlipJet.basisE b) (fun i =>
  (FlipJet.gaugedImag (fun k => if k = j then 2 else 0) i).cub -
  (FlipJet.gaugedImag FlipJet.zero i).cub)

def source (u : U) (x : V) (b : Bool) := val u (cubicCoord b) +
  ∑ j, (realPart x j - half u j) * val u (mixed b j)
def radial (u : U) (x : V) (i : Site) :=
  FlipJet.radialMap u (realPart x) i - realPart x i + val u (FlipJet.B i)/2
def gap (u : U) := 1 - val u FlipJet.m₂ / val u FlipJet.m₁
def slope (u : U) := 9 * val u FlipJet.m₁
def limiting (u : U) (x : V) : V :=
  ![radial u x 0,radial u x 1,radial u x 2,
    source u x false - gap u * unscale x 3 * val u FlipJet.q₂ - slope u * unscale x 4 * val u FlipJet.q₁,
    source u x true + gap u * unscale x 3 * val u FlipJet.q₁ - slope u * unscale x 4 * val u FlipJet.q₂]

end TriOctagon.ABC
