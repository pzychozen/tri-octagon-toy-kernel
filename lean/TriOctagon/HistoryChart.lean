module

public import TriOctagon.HistoryRows
public import TriOctagon.Coherence

/-! HISTORY (15). The ordered coordinates of the historical probability
chart, without any inference about the legacy floating-point zero branch. -/
@[expose] public section
noncomputable section
namespace TriOctagon.HistoryChart
open Historical Readouts Symmetry

def weight (x : Tri) (j : Site) :=
  if 0 < intensity x then Complex.normSq (x j) / intensity x else Complex.normSq (x j)

def coordinates (p : Site → ℝ) : ℝ × ℝ × ℝ :=
  ((p 0+p 1+p 2)/Real.sqrt 3, (p 0-p 1)/Real.sqrt 2,
    (p 0+p 1-2*p 2)/Real.sqrt 6)

def chart (x : Tri) := coordinates (weight x)

theorem zero : chart 0 = (0,0,0) := by simp [chart,coordinates,weight,intensity]

theorem balanced (x : Tri) (h : 0 < intensity x) : (chart x).1 = 1 / Real.sqrt 3 := by
  simp only [chart,coordinates,weight,ite_eq_left h,← add_div]
  rw [show Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2) =
    intensity x from rfl,div_self h.ne']

theorem coordinates_injective : Function.Injective coordinates := by
  intro p q h
  obtain ⟨h₁,h₂,h₃⟩ := (show
      (p 0+p 1+p 2)/Real.sqrt 3 = (q 0+q 1+q 2)/Real.sqrt 3 ∧
      (p 0-p 1)/Real.sqrt 2 = (q 0-q 1)/Real.sqrt 2 ∧
      (p 0+p 1-2*p 2)/Real.sqrt 6 = (q 0+q 1-2*q 2)/Real.sqrt 6 by
    simpa only [coordinates,Prod.mk.injEq] using h)
  have a := (div_left_inj₀ (by positivity : Real.sqrt 3 ≠ 0)).mp h₁
  have b := (div_left_inj₀ (by positivity : Real.sqrt 2 ≠ 0)).mp h₂
  have c := (div_left_inj₀ (by positivity : Real.sqrt 6 ≠ 0)).mp h₃
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  rcases hj with rfl|rfl|rfl <;> linarith

theorem fibre (x y : Tri) (hx : 0 < intensity x) (hy : 0 < intensity y) :
    chart x = chart y ↔ ∀ i, Complex.normSq (x i) * intensity y =
      Complex.normSq (y i) * intensity x := by
  rw [chart,chart,coordinates_injective.eq_iff,funext_iff]
  simp only [weight,ite_eq_left hx,ite_eq_left hy,div_eq_div_iff hx.ne' hy.ne']

theorem of_raw {x y : Tri} (h : Coherence.raw x = Coherence.raw y) :
    (chart x,intensity x) = (chart y,intensity y) := by
  have hk (i : Site) : Complex.normSq (x i) = Complex.normSq (y i) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,Coherence.modulus_eq h i]
  have he : intensity x = intensity y := by unfold intensity; rw [hk 0,hk 1,hk 2]
  have hw : weight x = weight y := by funext i; unfold weight; rw [he,hk i]
  rw [chart,chart,hw,he]

end TriOctagon.HistoryChart
