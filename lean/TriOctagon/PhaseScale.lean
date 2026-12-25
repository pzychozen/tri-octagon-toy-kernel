module

public import TriOctagon.PhaseJoint
public import TriOctagon.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A removable scaling for the Paper F observable. Real inputs give
(1+A)+itv, up to one phase common to the three channels. The parameter
z stays fixed. All seven state coordinates and z are complexified here. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

abbrev X := Tri × ℂ
abbrev P := X × X
def origin (φ : ℝ) (z : ℂ) : P := (0,(fun i => (q φ i:ℂ),z))
def enter (φ : ℝ) (w : ℂ × ℂ) : P := ((0,w.1),((origin φ 0).2.1,w.2))
def zeroed (p : P) : P := (0,p.2)
def total (v : Tri) := v 0 + v 1 + v 2
def b (g : ℝ) (p : P) := (1-3*(g:ℂ))*(1-9*p.2.2)
def scale (g ε : ℝ) (p : P) (i : Site) :=
  1-3*(g:ℂ)+(ε:ℂ)*(1-(1+p.1.1 i)^2-(p.1.2*p.2.1 i)^2)
def B (g ε : ℝ) (p : P) (i : Site) :=
  scale g ε p i * (1+p.1.1 i) + (g:ℂ) * (3+total p.1.1)
def C (g ε : ℝ) (p : P) (i : Site) :=
  scale g ε p i * p.2.1 i + (g:ℂ)*total p.2.1
def root (a : ℂ) := a ^ ((1/2:ℝ):ℂ)
def radius (g ε : ℝ) (p : P) (i : Site) :=
  root (B g ε p i ^ 2 + (p.1.2*C g ε p i)^2)
def wedge (g ε : ℝ) (p : P) (i j : Site) :=
  (B g ε p i * C g ε p j - B g ε p j * C g ε p i) /
    (radius g ε p i * radius g ε p j)
def harmonic (g ε : ℝ) (p : P) (i j : Site) :=
  3*wedge g ε p i j - 4*p.1.2^2*wedge g ε p i j ^ 3
def gauge (g : ℝ) (p : P) := (1-b g p)*total p.2.1/3
def D (g ε : ℝ) (p : P) (i : Site) :=
  p.2.2 * total (harmonic g ε p i) - gauge g p

def sinc := dslope Complex.sin 0
def Xstep (g ε : ℝ) (p : P) (i : Site) :=
  B g ε p i * Complex.cos (p.1.2 * D g ε p i) -
    p.1.2*C g ε p i * Complex.sin (p.1.2 * D g ε p i) - 1
def Ystep (g ε : ℝ) (p : P) (i : Site) :=
  (C g ε p i * Complex.cos (p.1.2 * D g ε p i) +
    B g ε p i * D g ε p i * sinc (p.1.2 * D g ε p i)) / b g p
def step (g ε : ℝ) (p : P) : P :=
  ((Xstep g ε p,b g p*p.1.2),(Ystep g ε p,p.2.2))

def det (p : P) (i j : Site) :=
  (1+p.1.1 i)*p.2.1 j - (1+p.1.1 j)*p.2.1 i
def project (p : P) (v : Vec) :=
  det p 1 2 * (v 0:ℂ) + det p 2 0 * (v 1:ℂ) + det p 0 1 * (v 2:ℂ)
def observe (φ : ℝ) (p : P) := Complex.arctan (-project p (q φ)/project p (perp φ))

variable {g ε φ : ℝ}

theorem b0 (hr : Range (1-3*g) ε) (φ : ℝ) : b g (origin φ 0) ≠ 0 := by
  simpa [b,origin] using (show ((1-3*g:ℝ):ℂ) ≠ 0 by exact_mod_cast (hr.r0.trans hr.ra).ne')

theorem sinc_zero : sinc 0 = 1 := by
  rw [sinc,dslope_same,(Complex.hasDerivAt_sin _).deriv,Complex.cos_zero]

theorem B_zeroed (g ε : ℝ) (p : P) (i : Site) : B g ε (zeroed p) i = 1 := by
  simp [B,scale,zeroed,total]
  ring

theorem radius_zeroed (g ε : ℝ) (p : P) (i : Site) : radius g ε (zeroed p) i = 1 := by
  rw [radius,B_zeroed]
  simp [root,zeroed]

theorem at_zeroed (ε : ℝ) {p : P} (hb : b g p ≠ 0) :
    step g ε (zeroed p) = zeroed p := by
  have h (i : Site) : C g ε (zeroed p) i + D g ε (zeroed p) i = b g p * p.2.1 i := by
    simp only [D,total,harmonic,wedge,B_zeroed,radius_zeroed]
    simp [C,scale,b,gauge,zeroed,total]
    ring
  have hx : Xstep g ε (zeroed p) = 0 := by
    funext i
    rw [Xstep,B_zeroed]
    simp [zeroed]
  have hy : Ystep g ε (zeroed p) = p.2.1 := by
    funext i
    rw [Ystep,B_zeroed,show (zeroed p).1.2 = 0 from rfl,zero_mul,Complex.cos_zero,
      mul_one,one_mul,sinc_zero,mul_one,h,show b g (zeroed p) = b g p from rfl,
      mul_div_cancel_left₀ _ hb]
  rw [step,hx,hy,show (zeroed p).1.2 = 0 from rfl,mul_zero]
  rfl

theorem project_origin (φ : ℝ) (z : ℂ) (w : Vec) :
    project (origin φ z) w = (spin (q φ) w : ℂ) := by
  simp [project,det,origin,spin]

end TriOctagon.PhaseScale
