module

public import TriOctagon.PhaseIncrement
public import TriOctagon.PhaseUnit
public import TriOctagon.D1Residual

/-! The actual derivative with respect to sync strength at zero, for
an arbitrary input family with the ungauged channel expansion. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology

def Shape (f : ℝ → Tri) (j : J) (c : Common) (φ : ℝ) :=
  ∀ i : Site, Input (fun t => f t i) (x j c φ i) (u j c φ i)
    (y j φ i) (v j c φ i) (w j c φ i)

def ShapeChange (f : ℝ → Tri) (j : J) (c : Common) (φ : ℝ) :=
  ∀ i : Site, EvenJ (fun t => (f t i).re) 0 (x j c φ i) (u j c φ i) ∧
    OddJ (fun t => (f t i).im) (y j φ i) (v j c φ i) (w j c φ i)

def force (z : Tri) (i : Site) := Native.kick 1 z i
def tangent (z : Tri) (i : Site) := z i * ((force z i:ℂ) * Complex.I)

theorem sync_derivative (z : Tri) (i : Site) :
    HasDerivAt (fun r : ℝ => Native.sync r z i) (tangent z i) 0 := by
  have hd : HasDerivAt (fun r : ℝ => ((r:ℂ) * (force z i:ℂ)) * Complex.I)
      ((force z i:ℂ)*Complex.I) 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_id' (0:ℝ))).mul_const (force z i:ℂ)).mul_const Complex.I
  have he := hd.cexp.const_mul (z i)
  simpa [Native.sync,Native.turn,Native.kick,force,tangent,Complex.ofReal_mul] using he

theorem around (f : Vec) (i : Site) :
    f (i-1) + f (i+1) = sum f - f i := by
  rcases (by decide : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · rw [show (0:Site)-1=2 by decide,zero_add,sum]
    ring
  · rw [sub_self,show (1:Site)+1=2 by decide,sum]
    ring
  · rw [show (2:Site)-1=1 by decide,show (2:Site)+1=0 by decide,sum]
    ring

theorem force_sum (z : Tri) (i : Site) :
    force z i = sum (fun l => Native.pair (z i) (z l)) := by
  have hh := around (fun l => Native.pair (z i) (z l)) i
  simp [force,Native.kick,hh]

variable {f : ℝ → Tri} {j : J} {c : Common} {φ : ℝ}

theorem Shape.force (h : Shape f j c φ) (i : Site) :
    OddJ (fun t => PhaseResponse.force (f t) i) (H₁ j φ i) (H₃ j c φ i) (H₅ j c φ i) := by
  have hp (l : Site) :
      OddJ (fun t => Native.pair (f t i) (f t l)) (3*diff (y j φ) i l)
        (3*diff (p₃ j c φ) i l-9/2*diff (y j φ) i l^3)
        (3*diff (p₅ j c φ) i l-27/2*diff (y j φ) i l^2*diff (p₃ j c φ) i l +
          81/40*diff (y j φ) i l^5) := (h i).phase.pair (h l).phase
  simp only [force_sum,H₁,H₃,H₅,sum]
  convert ((hp 0).add (hp 1)).add (hp 2) using 1 <;> ring

theorem Shape.variation (h : Shape f j c φ) :
    ShapeChange (fun t => tangent (f t)) (delta j) (commonDelta j c) φ := by
  intro i
  have hk := h.force i
  have hr := (EvenJ.const 0).sub ((h i).imag.product hk)
  have hm := hk.mul (h i).real
  simp only [tangent,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,add_zero,zero_sub]
  rw [← dx,← du,← dy,← dv,← dw]
  constructor
  · convert hr using 1
    · funext t; ring
    all_goals ring
  · convert hm using 1
    · funext t; ring
    all_goals ring

theorem native_response (h : Shape f j c φ) :
    ShapeChange (fun t i => deriv (fun r => Native.sync r (f t) i) 0)
      (delta j) (commonDelta j c) φ := by
  simp only [(sync_derivative _ _).deriv]
  exact h.variation

end TriOctagon.PhaseResponse
