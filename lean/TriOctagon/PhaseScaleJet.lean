module

public import TriOctagon.PhaseScaleLimit
public import TriOctagon.M2Angles

/-! For arbitrary finite phase strength the real terms through order two and imaginary terms through order three stay in the same modes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse M2Series Real

structure Low (f : ℝ → Tri) (j : J) (c : Common) (φ : ℝ) : Prop where
  real : ∀ i, E2 (fun t => (f t i).re) 1 (x j c φ i)
  imag : ∀ i, O3 (fun t => (f t i).im) (y j φ i) (v j c φ i)

namespace Low
variable {f : ℝ → Tri} {j : J} {c : Common} (h : Low f j c φ)
include h

theorem pre (g ε : ℝ) :
    Low (fun t => Native.pre ε g 1 (f t)) (amplitude (1-3*g) ε j)
      (commonAmp (1-3*g) ε j c) φ := by
  obtain ⟨hq,hs,_⟩ := plane φ
  unfold sum at hq hs
  have tr : E2 (fun t => (Graph.total (f t)).re) 3 (3*c.M) := by
    simp only [Graph.total,Complex.add_re]
    convert ((h.real 0).add (h.real 1)).add (h.real 2) using 1
    · norm_num
    · simp only [x]; linear_combination -j.X*hs
  have ti : O3 (fun t => (Graph.total (f t)).im) 0 (3*j.D*sin (3*φ)) := by
    simp only [Graph.total,Complex.add_im]
    convert ((h.imag 0).add (h.imag 1)).add (h.imag 2) using 1
    · simp only [y]; linear_combination -j.A*hq
    · simp only [v]; linear_combination -c.B*hq
  have hh (i : Site) : E2 (fun t => ‖f t i‖^2-1) 0 (2*x j c φ i+y j φ i ^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    convert (((h.real i).mul (h.real i)).add ((h.imag i).mulOdd (h.imag i))).sub (E2.const 1)
      using 1 <;> ring
  constructor
  · intro i
    simp only [(pre_split _ _ _ _).1,← ampX]
    convert (((h.real i).scale (1-3*g)).add (tr.scale g)).sub
      (((h.real i).mul (hh i)).scale ε) using 1 <;> ring
  · intro i
    simp only [(pre_split _ _ _ _).2,← ampV]
    convert (((h.imag i).scale (1-3*g)).add (ti.scale g)).sub
      (((h.imag i).mulEven (hh i)).scale ε) using 1
    · simp only [y,amplitude]; ring
    · ring

theorem args (i : Site) :
    O3 (fun t => (f t i).arg) (y j φ i) (p₃ j c φ i) := by
  simpa only [div_one,p₃] using arg_jet (z:=fun t => f t i) (h.real i) (h.imag i) zero_lt_one

theorem kick (z : ℝ) (i : Site) :
    O3 (fun t => Native.kick z (f t) i) ((-9*z*j.A)*q φ i) ((z*h₃ j c)*q φ i) := by
  have a (l : Site) := (((h.args l).sub (h.args i)).scale 3).sin
  have k : O3 (fun t => force (f t) i) (H₁ j φ i) (H₃ j c φ i) := by
    simp only [force_sum,Native.pair,H₁,H₃,sum]
    convert ((a 0).add (a 1)).add (a 2) using 1 <;> unfold diff <;> ring
  rw [H1,H3] at k
  have e : (fun t => Native.kick z (f t) i) = fun t => z * force (f t) i := by
    funext t; simp [Native.kick,force]
  rw [e]
  convert k.scale z using 1 <;> ring

end Low

def realCost (a α : ℝ) := a*α+α^2/2
def imagCost (a α : ℝ) := a*α^2/2+α^3/6

def rotated (j : J) (α : ℝ) : J :=
  ⟨1,j.X-k*realCost j.A α,0,j.A+α,j.D+j.X*α/3-k*imagCost j.A α/3,0⟩

def rotatedC (j : J) (c : Common) (α β : ℝ) : Common :=
  ⟨c.M-realCost j.A α/3,0,0,c.B+j.X*α*k+c.M*α+β-imagCost j.A α/2,0,0⟩

theorem Low.sync {f : ℝ → Tri} {j : J} {c : Common} (h : Low f j c φ) (z : ℝ) :
    Low (fun t => Native.sync z (f t)) (rotated j (-9*z*j.A))
      (rotatedC j c (-9*z*j.A) (z*h₃ j c)) φ := by
  let α := -9*z*j.A
  let β := z*h₃ j c
  have ha (i : Site) : O3 (fun t => Native.kick z (f t) i) (α*q φ i) (β*q φ i) :=
    h.kick z i
  constructor
  · intro i
    have hr := ((h.real i).mul (ha i).cos).sub ((h.imag i).mulOdd (ha i).sin)
    simp only [Native.sync,Native.turn,Complex.exp_mul_I,Complex.mul_re,Complex.add_re,
      Complex.add_im,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_add,add_zero,sub_zero,mul_one]
    convert hr using 1
    · ring
    · simp only [x,y,rotated,rotatedC,realCost,← show α = -9*z*j.A from rfl]
      linear_combination (j.A*α+α^2/2)*(table φ i).uu
  · intro i
    have hi := ((h.imag i).mulEven (ha i).cos).add ((ha i).sin.mulEven (h.real i))
    simp only [Native.sync,Native.turn,Complex.exp_mul_I,Complex.mul_re,Complex.add_re,
      Complex.add_im,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
      zero_add,add_zero,sub_zero,mul_one]
    convert hi using 1
    · funext t; ring
    · simp only [y,rotated,α]; ring
    · simp only [v,y,x,rotated,rotatedC,imagCost,← show α = -9*z*j.A from rfl,
        ← show β = z*h₃ j c from rfl]
      linear_combination (j.A*α^2/2+α^3/6)*third (table φ i) - j.X*α*(table φ i).uv

end TriOctagon.PhaseScale
