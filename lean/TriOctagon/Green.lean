module

public import TriOctagon.Contour
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# GM06 C05. The rim measurement as a finite disk average

The two scalar components are in an oriented orthonormal frame in the
receiving plane. The hypotheses spell out the ordinary polar chain rule
and the integrability used in changing the order of integration.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Green
open MeasureTheory Real
open scoped Interval

abbrev Polar := ℝ → ℝ → ℝ

def disk (b : ℝ) (H : Polar) :=
  ∫ r in (0:ℝ)..b, r * (∫ θ in (0:ℝ)..2*π, H r θ)

def average (b : ℝ) (H : Polar) := disk b H / (π*b^2)

structure Chart where
  A : Polar
  B : Polar
  Ax : Polar
  Ay : Polar
  Bx : Polar
  By : Polar

def rim (p : Chart) (r θ : ℝ) := -sin θ*p.A r θ + cos θ*p.B r θ
def radial (p : Chart) (r θ : ℝ) := cos θ*p.A r θ + sin θ*p.B r θ
def curl (p : Chart) (r θ : ℝ) := p.Bx r θ - p.Ay r θ
def radialDiff (p : Chart) (r θ : ℝ) :=
  rim p r θ + r * (-sin θ*(cos θ*p.Ax r θ + sin θ*p.Ay r θ) +
                   cos θ*(cos θ*p.Bx r θ + sin θ*p.By r θ))

structure Regular (p : Chart) (b : ℝ) : Prop where
  ar : ∀ r ∈ [[0,b]], ∀ θ ∈ [[0,2*π]], HasDerivAt (fun t => p.A t θ)
    (cos θ*p.Ax r θ + sin θ*p.Ay r θ) r
  br : ∀ r ∈ [[0,b]], ∀ θ ∈ [[0,2*π]], HasDerivAt (fun t => p.B t θ)
    (cos θ*p.Bx r θ + sin θ*p.By r θ) r
  at' : ∀ r ∈ [[0,b]], ∀ θ ∈ [[0,2*π]], HasDerivAt (p.A r)
    (r*(-sin θ*p.Ax r θ + cos θ*p.Ay r θ)) θ
  bt : ∀ r ∈ [[0,b]], ∀ θ ∈ [[0,2*π]], HasDerivAt (p.B r)
    (r*(-sin θ*p.Bx r θ + cos θ*p.By r θ)) θ
  closed : ∀ r ∈ [[0,b]], p.A r (2*π) = p.A r 0
  row : ∀ r ∈ [[0,b]], IntervalIntegrable (radialDiff p r) volume 0 (2*π)
  flux : ∀ r ∈ [[0,b]], IntervalIntegrable (curl p r) volume 0 (2*π)
  col : ∀ θ ∈ [[0,2*π]], IntervalIntegrable (fun r => radialDiff p r θ) volume 0 b
  swap : IntegrableOn (Function.uncurry (radialDiff p)) (Set.uIoc 0 b ×ˢ Set.uIoc 0 (2*π))

theorem radial_rate {p : Chart} {b : ℝ} (h : Regular p b)
    {r θ : ℝ} (hr : r ∈ [[0,b]]) (ht : θ ∈ [[0,2*π]]) :
    HasDerivAt (fun t => t*rim p t θ) (radialDiff p r θ) r := by
  convert (hasDerivAt_id' r).mul (((h.ar r hr θ ht).const_mul (-sin θ)).add
    ((h.br r hr θ ht).const_mul (cos θ))) using 1
  · rfl
  simp [radialDiff,rim]

theorem angular_rate {p : Chart} {b : ℝ} (h : Regular p b)
    {r θ : ℝ} (hr : r ∈ [[0,b]]) (ht : θ ∈ [[0,2*π]]) :
    HasDerivAt (radial p r) (radialDiff p r θ - r*curl p r θ) θ := by
  convert ((hasDerivAt_cos θ).mul (h.at' r hr θ ht)).add
    ((hasDerivAt_sin θ).mul (h.bt r hr θ ht)) using 1
  · rfl
  unfold radialDiff rim curl
  linear_combination r*(p.Bx r θ - p.Ay r θ) * sin_sq_add_cos_sq θ

theorem turn {p : Chart} {b : ℝ} (h : Regular p b) {r : ℝ} (hr : r ∈ [[0,b]]) :
    (∫ θ in (0:ℝ)..2*π, radialDiff p r θ) = r*(∫ θ in (0:ℝ)..2*π, curl p r θ) := by
  have hi := (h.flux r hr).const_mul r
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht => angular_rate h hr ht) ((h.row r hr).sub hi)
  simp only [intervalIntegral.integral_sub (h.row r hr) hi,
    intervalIntegral.integral_const_mul,radial,h.closed r hr,cos_two_pi,sin_two_pi,cos_zero,
    sin_zero,zero_mul,sub_self] at he
  exact sub_eq_zero.mp he

theorem stokes {p : Chart} {b : ℝ} (hb : 0 < b) (h : Regular p b) :
    Contour.continuousReading (rim p b) b = average b (curl p) := by
  have he : disk b (curl p) = b*(∫ θ in (0:ℝ)..2*π, rim p b θ) := by
    unfold disk
    have hu : (∫ r in (0:ℝ)..b, r*(∫ θ in (0:ℝ)..2*π, curl p r θ)) =
        (∫ r in (0:ℝ)..b, ∫ θ in (0:ℝ)..2*π, radialDiff p r θ) :=
      intervalIntegral.integral_congr (fun _ hr => (turn h hr).symm)
    rw [hu,intervalIntegral_intervalIntegral_swap h.swap,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ ht => ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hr => radial_rate h hr ht)
      (h.col θ ht),zero_mul,sub_zero]
  rw [average,he,Contour.continuousReading]
  field_simp

end TriOctagon.Green
