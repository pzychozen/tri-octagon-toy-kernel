module

public import TriOctagon.Lens

/-!
Covariance of the signed Z_macro readout. Lens.harmonic is used with the
entire scalar envelope factored into amplitude a. Signed height changes
the actual horizontal bearing whenever the scalar is negative. Nothing here
assigns a gap, chooses transport, or evolves a pole.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnZ
open Lens
open scoped Real

abbrev Point := ℝ × ℝ × ℝ

def point (a lock θ : ℝ) : Point :=
  let h := harmonic a lock θ
  (h * Real.cos θ, h * Real.sin θ, h)

/-- Rotate the horizontal plane by d, scale all coordinates by k and
    multiply the vertical component by ε (here 1 or -1). -/
def turn (k ε d : ℝ) (p : Point) : Point :=
  (k*(p.1*Real.cos d - p.2.1*Real.sin d),
   k*(p.1*Real.sin d + p.2.1*Real.cos d),
   ε*k*p.2.2)

theorem staged_height (x : Readouts.Triad) (s lock θ decay t : ℝ) :
    (point (s * rho x * Real.exp (-decay*t)) lock θ).2.2 = staged x s lock θ decay t := by
  simp only [point, staged, harmonic]
  ring

theorem scale (a lock θ k : ℝ) :
    point (k*a) lock θ =
      (k*(point a lock θ).1, k*(point a lock θ).2.1, k*(point a lock θ).2.2) := by
  simp only [point,harmonic,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem half_height (a lock θ : ℝ) :
    harmonic a lock (θ+π) = - harmonic a lock θ := by
  rw [show θ+π=θ+2*π/3+π/3 by ring, (harmonic_shift _ _ _).1, (harmonic_shift _ _ _).2]

theorem half (a lock θ k : ℝ) :
    point (k*a) lock (θ+π) =
      (k*(point a lock θ).1,k*(point a lock θ).2.1,-k*(point a lock θ).2.2) := by
  rw [scale]
  simp only [point, half_height, Real.cos_add_pi, Real.sin_add_pi, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem fixed_half (a lock θ : ℝ) :
    point a lock (θ+π) =
      ((point a lock θ).1,(point a lock θ).2.1,-(point a lock θ).2.2) := by
  simpa using half a lock θ 1

theorem horizontal (a lock θ k d : ℝ)
    (same : harmonic a lock (θ+d) = harmonic a lock θ) :
    point (k*a) lock (θ+d) = turn k 1 d (point a lock θ) := by
  rw [scale]
  simp only [point,turn,same,Real.sin_add,Real.cos_add,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem ahead120 (a lock θ k : ℝ) :
    point (k*a) lock (θ+2*π/3) = turn k 1 (2*π/3) (point a lock θ) :=
  horizontal _ _ _ _ _ (harmonic_shift a lock θ).2

theorem back120 (a lock θ k : ℝ) :
    point (k*a) lock (θ+ -(2*π/3)) = turn k 1 (-(2*π/3)) (point a lock θ) := by
  apply horizontal
  simpa using (harmonic_shift a lock (θ+ -(2*π/3))).2.symm

theorem ahead60 (a lock θ k : ℝ) :
    point (k*a) lock (θ+π/3) = turn k (-1) (-(2*π/3)) (point a lock θ) := by
  rw [show θ+π/3 = θ+ -(2*π/3)+π by ring, fixed_half, back120]
  simp [turn]

theorem back60 (a lock θ k : ℝ) :
    point (k*a) lock (θ+ -(π/3)) = turn k (-1) (2*π/3) (point a lock θ) := by
  have h := fixed_half (k*a) lock (θ+ -(π/3))
  rw [show θ+ -(π/3)+π=θ+2*π/3 by ring,ahead120] at h
  rw [show turn k (-1) (2*π/3) (point a lock θ) =
    ((turn k 1 (2*π/3) (point a lock θ)).1,
     (turn k 1 (2*π/3) (point a lock θ)).2.1,
    -(turn k 1 (2*π/3) (point a lock θ)).2.2) by simp [turn],h]
  simp

end TriOctagon.ReturnZ
