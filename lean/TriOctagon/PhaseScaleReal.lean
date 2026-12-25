module

public import TriOctagon.PhaseScaleTube

/-! Reality of the transformed recurrence and readout on the physical slice. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

def Fixed (z : ℂ) := (z.re:ℂ) = z

namespace Fixed
variable {x y : ℂ}

theorem ofReal (r : ℝ) : Fixed ↑r := rfl
theorem nat (n : ℕ) : Fixed ↑n := by simpa using ofReal n
theorem zero : Fixed 0 := by simpa using ofReal 0
theorem one : Fixed 1 := by simpa using ofReal 1

theorem mk {a : ℝ} (h : (a:ℂ) = x) : Fixed x := h ▸ ofReal a
theorem eq (h : Fixed x) : (x.re:ℂ) = x := h
theorem imag (h : Fixed x) : x.im = 0 := by rw [← h.eq]; rfl

theorem add (a : Fixed x) (b : Fixed y) : Fixed (x+y) :=
  mk (a:=x.re+y.re) (by rw [Complex.ofReal_add,a.eq,b.eq])
theorem sub (a : Fixed x) (b : Fixed y) : Fixed (x-y) :=
  mk (a:=x.re-y.re) (by rw [Complex.ofReal_sub,a.eq,b.eq])
theorem neg (a : Fixed x) : Fixed (-x) :=
  mk (a:=-x.re) (by rw [Complex.ofReal_neg,a.eq])
theorem mul (a : Fixed x) (b : Fixed y) : Fixed (x*y) :=
  mk (a:=x.re*y.re) (by rw [Complex.ofReal_mul,a.eq,b.eq])
theorem pow (a : Fixed x) (n : ℕ) : Fixed (x^n) :=
  mk (a:=x.re^n) (by rw [Complex.ofReal_pow,a.eq])
theorem div (a : Fixed x) (b : Fixed y) : Fixed (x/y) :=
  mk (a:=x.re/y.re) (by rw [Complex.ofReal_div,a.eq,b.eq])

theorem cos (a : Fixed x) : Fixed (Complex.cos x) :=
  mk (a:=Real.cos x.re) (by rw [Complex.ofReal_cos,a.eq])
theorem sin (a : Fixed x) : Fixed (Complex.sin x) :=
  mk (a:=Real.sin x.re) (by rw [Complex.ofReal_sin,a.eq])
theorem sincR (a : Fixed x) : Fixed (sinc x) := by
  by_cases h : x = 0
  · rw [h,sinc_zero]; exact one
  rw [sinc,dslope_of_ne _ h,slope_def_field,Complex.sin_zero,sub_zero,sub_zero]
  exact a.sin.div a

theorem totalR {w : Tri} (a : ∀ i, Fixed (w i)) : Fixed (total w) :=
  ((a 0).add (a 1)).add (a 2)
theorem pairX (a : Fixed x) (b : Fixed y) : ((x+y*Complex.I).re:ℂ) = x := by
  simp [Complex.mul_re,b.imag,a.eq]
theorem pairY (a : Fixed x) (b : Fixed y) : ((x+y*Complex.I).im:ℂ) = y := by
  simp [Complex.mul_im,a.imag,b.eq]
theorem pairNorm (a : Fixed x) (b : Fixed y) :
    (‖x+y*Complex.I‖:ℂ) = root (x^2+y^2) := by
  rw [Complex.norm_def,Real.sqrt_eq_rpow,Complex.ofReal_cpow (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_apply,Complex.ofReal_add,Complex.ofReal_mul,a.pairX b,a.pairY b,
    root,pow_two]
theorem four : Fixed 4 := by simpa using nat 4
theorem three : Fixed 3 := by simpa using nat 3
theorem nine : Fixed 9 := by simpa using nat 9

end Fixed

structure RealInput (p : P) : Prop where
  x : ∀ i, Fixed (p.1.1 i)
  t : Fixed p.1.2
  v : ∀ i, Fixed (p.2.1 i)
  z : Fixed p.2.2

namespace RealInput
variable {p : P} (h : RealInput p)
open Fixed

theorem start (φ t z : ℝ) : RealInput (enter φ (↑t,↑z)) :=
  ⟨fun _ => zero,ofReal t,fun i => ofReal (q φ i),ofReal z⟩

include h
theorem mult : Fixed (b g p) :=
  (one.sub (three.mul (ofReal g))).mul (one.sub (nine.mul h.z))
theorem scalar (i : Site) : Fixed (scale g ε p i) :=
  (one.sub (three.mul (ofReal g))).add ((ofReal ε).mul
    ((one.sub ((one.add (h.x i)).pow 2)).sub ((h.t.mul (h.v i)).pow 2)))
theorem re (i : Site) : Fixed (B g ε p i) :=
  ((h.scalar i).mul (one.add (h.x i))).add ((ofReal g).mul (three.add (totalR h.x)))
theorem im (i : Site) : Fixed (C g ε p i) :=
  ((h.scalar i).mul (h.v i)).add ((ofReal g).mul (totalR h.v))
theorem rad (i : Site) : Fixed (radius g ε p i) :=
  Fixed.mk ((h.re (g:=g) (ε:=ε) i).pairNorm (h.t.mul (h.im (g:=g) (ε:=ε) i)))
theorem area (i j : Site) : Fixed (wedge g ε p i j) :=
  (((h.re i).mul (h.im j)).sub ((h.re j).mul (h.im i))).div ((h.rad i).mul (h.rad j))
theorem pair (i j : Site) : Fixed (harmonic g ε p i j) :=
  (three.mul (h.area i j)).sub ((four.mul (h.t.pow 2)).mul ((h.area i j).pow 3))
theorem common : Fixed (gauge g p) :=
  (((one.sub h.mult).mul (totalR h.v))).div three
theorem delta (i : Site) : Fixed (D g ε p i) :=
  (h.z.mul (totalR (h.pair i))).sub h.common
theorem next : RealInput (step g ε p) :=
  ⟨fun i => (((h.re i).mul (h.t.mul (h.delta i)).cos).sub
    ((h.t.mul (h.im i)).mul (h.t.mul (h.delta i)).sin)).sub one,
    h.mult.mul h.t,
    fun i => (((h.im i).mul (h.t.mul (h.delta i)).cos).add
      (((h.re i).mul (h.delta i)).mul (h.t.mul (h.delta i)).sincR)).div h.mult,h.z⟩

end RealInput

end TriOctagon.PhaseScale
