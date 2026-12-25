module

public import TriOctagon.PhaseRemainder
public import TriOctagon.D1Coordinates

/-! Derive the phase series without an arctan branch. Normalization gives
the sine and cosine jets of the native argument. The exact triple-angle
identity then produces the three coefficients in Appendix B. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Filter Topology

def arg3 (x y v : ℝ) := v - x*y - y^3/3
def arg5 (x u y v w : ℝ) := w - x*v + (x^2-u)*y - y^2*v + x*y^3 + y^5/5

structure Input (f : ℝ → ℂ) (x u y v w : ℝ) : Prop where
  real : EvenJ (fun t => (f t).re) 1 x u
  imag : OddJ (fun t => (f t).im) y v w

def unitR (f : ℝ → ℂ) (t : ℝ) := (f t).re * ‖f t‖⁻¹
def unitI (f : ℝ → ℂ) (t : ℝ) := (f t).im * ‖f t‖⁻¹

structure Phase (f : ℝ → ℂ) (y b c : ℝ) : Prop where
  ne : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ 0
  real : EvenJ (unitR f) 1 (-y^2/2) (-y*b+y^4/24)
  imag : OddJ (unitI f) y (b-y^3/6) (c-y^2*b/2+y^5/120)

variable {x u y v w : ℝ} {f g : ℝ → ℂ}

theorem Input.square (h : Input f x u y v w) :
    EvenJ (fun t => ‖f t‖^2) 1 (2*x+y^2) (2*u+x^2+2*y*v) := by
  have he := (h.real.mul h.real).add (h.imag.product h.imag)
  simp only [Complex.sq_norm,Complex.normSq_apply]
  convert he using 1 <;> ring

theorem Input.recip (h : Input f x u y v w) :
    EvenJ (fun t => ‖f t‖⁻¹) 1 (-x-y^2/2) (x^2-u-y*v+3*x*y^2/2+3*y^4/8) := by
  have he := h.square.root.recip
  simp only [Real.sqrt_sq (norm_nonneg _)] at he
  convert he using 1 <;> ring

theorem Input.phase (h : Input f x u y v w) : Phase f y (arg3 x y v) (arg5 x u y v w) := by
  constructor
  · filter_upwards [h.real.limit.eventually_ne one_ne_zero] with t ht
    intro hz
    exact ht (by rw [hz]; rfl)
  · unfold unitR arg3
    convert h.real.mul h.recip using 1 <;> ring
  · unfold unitI arg5 arg3
    convert h.imag.mul h.recip using 1 <;> ring

variable {a b c d e l : ℝ}

theorem Phase.difference (hf : Phase f a b c) (hg : Phase g d e l) :
    OddJ (fun t => D1.sine (f t) (g t)) (d-a) (e-b-(d-a)^3/6)
      (l-c-(d-a)^2*(e-b)/2+(d-a)^5/120) := by
  have he : (fun t => D1.sine (f t) (g t)) =
      fun t => unitI g t * unitR f t - unitI f t * unitR g t := by
    funext t
    simp only [D1.sine,unitI,unitR,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he]
  convert (hg.imag.mul hf.real).sub (hf.imag.mul hg.real) using 1 <;> ring

theorem Phase.pair (hf : Phase f a b c) (hg : Phase g d e l) :
    OddJ (fun t => Native.pair (f t) (g t)) (3*(d-a)) (3*(e-b) - 9/2*(d-a)^3)
      (3*(l-c)-27/2*(d-a)^2*(e-b)+81/40*(d-a)^5) := by
  have hs := hf.difference hg
  have ht := (hs.scale 3).sub ((hs.mul (hs.product hs)).scale 4)
  have hr : (fun t => 3*D1.sine (f t) (g t) - 4*(D1.sine (f t) (g t) *
      (D1.sine (f t) (g t) * D1.sine (f t) (g t)))) =ᶠ[𝓝 0] fun t => Native.pair (f t) (g t) := by
    filter_upwards [hf.ne,hg.ne] with t h₁ h₂
    rw [D1.triple_pair h₁ h₂,D1.triple]
    ring
  convert ht.congr hr using 1 <;> ring

end TriOctagon.PhaseResponse
