module

public import TriOctagon.M2Variation

/-! Propagation of the cubic input correction and of the parameter change
through the coupled angles. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open FlipArithmetic FlipJet Filter Topology
open Alternating (Tri)

def basePhase (x : U) (i : Site) := val x (M η i) / x i
def shiftPhase (x z : U) (i : Site) := Mu x z i / x i
def slopeAngle (x z : U) (ν : ℝ) (i : Site) :=
  shiftPhase x z i + (val x critical * (3*(sumR (shiftPhase x z) - 3*shiftPhase x z i)) +
    ν * (3*(sumR (basePhase x) - 3*basePhase x i)))
def slopeIm (x z : U) (ν : ℝ) (i : Site) := slopeAngle x z ν i * x i
def family (x : U) (μ : ℝ → ℝ) (t : ℝ) := Alternating.paper x (val x m₁) (μ t)
def tilt (x : U) (y : ℝ → Tri) (μ : ℝ → ℝ) (i : Site) (t : ℝ) :=
  (pre x y t i).arg + Native.kick (family x μ t).l (pre x y t) i
def driven (x : U) (y : ℝ → Tri) (μ : ℝ → ℝ) (t : ℝ) := Alternating.F (family x μ t) (y t)

variable {x z : U} {v : R} {y : ℝ → Tri} {μ : ℝ → ℝ} {ν : ℝ}

theorem Input.phase (hy : Input x v z y) (h : Host x) (fx : Mu x x = x) (i : Site) :
    Shift x (fun t => (pre x y t i).arg) (φ v i) (shiftPhase x z i) := by
  obtain ⟨hr,hi⟩ := hy.pre_jet fx i
  exact Shift.arg (Y:=fun t => pre x y t i) (p:=FlipJet.im v i) (a:=u i) (b:=re₂ v i) hr hi (pos h i)

theorem Input.pair (hy : Input x v z y) (h : Host x) (fx : Mu x x = x) (i j : Site) :
    Shift x (fun t => Native.pair (pre x y t i) (pre x y t j)) (FlipJet.pair v i j)
      (3*(shiftPhase x z j - shiftPhase x z i)) := by
  have H := (((hy.phase h fx j).diff (hy.phase h fx i)).scale 3).sin
  rw [coefficient_three] at H
  exact H

theorem lambda_family (x : U) (hp : E2 μ 0 ν) :
    E2 (fun t => (family x μ t).l) (val x critical) ν := by
  have H := (E2.const (val x critical)).add hp
  rw [add_zero,zero_add,← lambda_critical] at H
  rw [← lambda_critical]
  simpa only [family,model,Alternating.paper,add_zero] using H

theorem Input.tilt (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) (i : Site) : Shift x (tilt x y μ i) (angle v i) (slopeAngle x z ν i) := by
  have H := (hy.phase h fx i).add (((hy.pair h fx i (i-1)).add (hy.pair h fx i (i+1))).modulate
    (a:=critical) (lambda_family x hp))
  have ha (f : U) :
      3*(f (i-1)-f i) + 3*(f (i+1)-f i) = 3*(sumR f - 3*f i) := by
    linear_combination 3 * neighbors f i
  have hb : val x (((FlipJet.pair v i (i-1)).add (FlipJet.pair v i (i+1))).lin) =
      3*(sumR (basePhase x)-3*basePhase x i) := by
    simp only [FlipJet.pair,φ,Odd.add,Odd.sin,Odd.scale,Odd.diff,Odd.atan,
      Odd.divEven,FlipJet.im,val_add,val_mul,val_sub,val_div,u,val_coord,coefficient_three]
    exact ha (basePhase x)
  rw [ha,hb] at H
  exact H

theorem Input.driven (hy : Input x v z y) (h : Host x) (fx : Mu x x = x)
    (hp : E2 μ 0 ν) (i : Site) :
    E2 (fun t => (driven x y μ t i).re) (x i) (val x (real₂ v i)) ∧
    Shift x (fun t => (driven x y μ t i).im) (imag v i) (slopeIm x z ν i) := by
  obtain ⟨hr,hi⟩ := hy.pre_jet fx i
  have hm : E2 (fun t => ‖pre x y t i‖) (x i) (val x (radius₂ v i)) := by
    simp only [radius₂,FlipJet.sq,val_add,val_div,val_mul,u,val_coord,coefficient_two]
    exact norm_jet (z:=fun t => pre x y t i) hr hi (pos h i)
  have phase := hy.tilt h fx hp i
  have hr' := hm.mul phase.cos
  rw [mul_one,mul_one] at hr'
  have hi' := phase.sin.mulEven (a:=u i) (b:=radius₂ v i) hm
  simp only [M2Series.driven,Alternating.F,Native.step,Native.sync,Native.turn_eq_polar,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  refine ⟨hr',?_⟩
  change Shift x (fun t => ‖pre x y t i‖ * Real.sin (M2Series.tilt x y μ i t)) (imag v i) (slopeIm x z ν i)
  simp only [mul_comm ‖pre x y _ i‖]
  exact hi'

def common (x z : U) (ν : ℝ) :=
  3 * val x critical * sumR (shiftPhase x z) + 3*ν * sumR (basePhase x)

theorem slope_formula (h : Host x) (z : U) (ν : ℝ) (i : Site) :
    slopeIm x z ν i = (1-9*val x critical)*Mu x z i - 9*ν*val x (M η i) +
      common x z ν * x i := by
  have hs : shiftPhase x z i * x i = Mu x z i := div_mul_cancel₀ _ (pos h i).ne'
  have hb : basePhase x i * x i = val x (M η i) := div_mul_cancel₀ _ (pos h i).ne'
  unfold slopeIm slopeAngle common
  linear_combination (1-9*val x critical)*hs - 9*ν*hb

end TriOctagon.M2Series
