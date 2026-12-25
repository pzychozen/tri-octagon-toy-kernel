module

public import TriOctagon.PhaseScaleReal

/-! The common phase removed by the scale chart cancels exactly in native projection. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

def decode (p : P) (i : Site) : ℂ := (1+p.1.1 i) + p.1.2*p.2.1 i*Complex.I
def out (g ε : ℝ) (p : P) := Native.pre ε g 1 (decode p)
def shift (g : ℝ) (p : P) := Complex.exp (p.1.2*gauge g p*Complex.I)

theorem square {x y : ℂ} (hx : Fixed x) (hy : Fixed y) :
    (‖x+y*Complex.I‖:ℂ)^2 = x^2+y^2 := by
  rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,hx.pairX hy,hx.pairY hy,pow_two]

theorem sinc_id (x : ℂ) : x*sinc x = Complex.sin x := by
  rw [sinc,ds_identity,Complex.sin_zero,sub_zero]

namespace RealInput
variable {p : P} (h : RealInput p)
include h

theorem pre (g ε : ℝ) (i : Site) : out g ε p i =
    B g ε p i + p.1.2*C g ε p i * Complex.I := by
  rw [out,Native.pre,Graph.lap_total,Pi.one_apply,Complex.ofReal_one]
  have e : (‖decode p i‖:ℂ)^2 = _ := square (Fixed.one.add (h.x i)) (h.t.mul (h.v i))
  rw [e]
  simp only [decode,B,C,scale,Graph.total,total]
  ring

theorem pre_x (g ε : ℝ) (i : Site) :
    ((out g ε p i).re:ℂ) = B g ε p i := by
  rw [h.pre]; exact (h.re i).pairX (h.t.mul (h.im i))

theorem pre_y (g ε : ℝ) (i : Site) :
    ((out g ε p i).im:ℂ) = p.1.2*C g ε p i := by
  rw [h.pre]; exact (h.re i).pairY (h.t.mul (h.im i))

theorem pre_r (g ε : ℝ) (i : Site) :
    (‖out g ε p i‖:ℂ) = radius g ε p i := by
  rw [h.pre]; exact (h.re i).pairNorm (h.t.mul (h.im i))

theorem regular (hn : ∀ i, B g ε p i ≠ 0) (i : Site) : out g ε p i ≠ 0 := by
  intro hz
  have e := h.pre_x g ε i
  rw [hz,Complex.zero_re,Complex.ofReal_zero] at e
  exact hn i e.symm

theorem sin_pair (i j : Site) (g ε : ℝ) :
    (D1.sine (out g ε p i) (out g ε p j) : ℂ) = p.1.2 * wedge g ε p i j := by
  unfold D1.sine wedge
  push_cast
  simp only [h.pre_x,h.pre_y,h.pre_r]
  ring

theorem paired (hn : ∀ i, B g ε p i ≠ 0) (i j : Site) :
    (Native.pair (out g ε p i) (out g ε p j) : ℂ) = p.1.2 * harmonic g ε p i j := by
  rw [D1.triple_pair (h.regular hn i) (h.regular hn j),D1.triple]
  push_cast
  rw [h.sin_pair,harmonic]
  ring

theorem kick (hn : ∀ i, B g ε p i ≠ 0) (i : Site) :
    (Native.kick p.2.2.re (out g ε p) i:ℂ) = p.1.2*gauge g p + p.1.2*D g ε p i := by
  have e : Native.kick p.2.2.re (out g ε p) i =
      p.2.2.re * PhaseResponse.force (out g ε p) i := by
    simp [Native.kick,PhaseResponse.force]
  rw [e,PhaseResponse.force_sum,Angular.sum]
  push_cast
  simp only [h.z.eq,h.paired hn,D,total]
  ring

theorem unit (g : ℝ) : ‖shift g p‖ = 1 := by
  have e := (h.t.mul (h.common (g:=g))).eq
  rw [shift,←e,Complex.norm_exp_ofReal_mul_I]

end RealInput

theorem shifted {p : P} (hb : b g p ≠ 0) (i : Site) :
    decode (step g ε p) i =
      (B g ε p i+p.1.2*C g ε p i*Complex.I)*Complex.exp (p.1.2*D g ε p i*Complex.I) := by
  rw [decode,step]
  dsimp only
  rw [Xstep,Ystep,mul_comm (b g p),mul_assoc p.1.2 (b g p),mul_div_cancel₀ _ hb,Complex.exp_mul_I]
  have hi := Complex.I_sq
  have e := sinc_id (p.1.2*D g ε p i)
  linear_combination B g ε p i * Complex.I * e -
    p.1.2 * C g ε p i * Complex.sin (p.1.2*D g ε p i) * hi

theorem RealInput.transport {p : P} (h : RealInput p) (hb : b g p ≠ 0)
    (hn : ∀ i, B g ε p i ≠ 0) :
    Native.step ε g p.2.2.re 1 (decode p) =
      Symmetry.rotate (shift g p) (decode (step g ε p)) := by
  funext i
  change out g ε p i * Complex.exp (↑(Native.kick p.2.2.re (out g ε p) i) * Complex.I) = _
  rw [h.kick hn,add_mul,Complex.exp_add,h.pre,Symmetry.rotate,shifted hb,shift]
  ring

end TriOctagon.PhaseScale
