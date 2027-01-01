import Origins
import Arrival

/-! A convex separation certificate covering the entire endpoint domain.
The native output bounds are pre-gauge. -/
noncomputable section
namespace TriOctagon.CycleBoxes
open StripGraph Alternating
open Strip (V)
open StripNewton (Parameters domain)
open Readouts (Triad mirror)
open VesicaOrigins (equisided d2)

def Clear (x : Triad) : Prop :=
  |(x 0).re - (x 1).re| ≤ 1/10 ∧ |(x 0).im - (x 1).im| ≤ 1/10 ∧
  2/5 ≤ (x 2).re - (x 0).re

def Small (a : Boxes.Box) : Prop :=
  -Boxes.S ≤ 10*a.lo ∧ 10*a.hi ≤ Boxes.S

theorem small {a : Boxes.Box} {x : ℝ} (h : Boxes.In a x) (ha : Small a) : |x| ≤ 1/10 := by
  have l : -(Boxes.S:ℝ) ≤ 10*a.lo := by exact_mod_cast ha.1
  have u : 10*(a.hi:ℝ) ≤ Boxes.S := by exact_mod_cast ha.2
  apply abs_le.mpr
  constructor <;> apply (mul_le_mul_iff_left₀ Boxes.positive).mp <;> linarith only [l,u,h.1,h.2]

theorem large {a : Boxes.Box} {x : ℝ} (h : Boxes.In a x)
    (ha : 2*Boxes.S ≤ 5*a.lo) : 2/5 ≤ x := by
  have l : 2*(Boxes.S:ℝ) ≤ 5*a.lo := by exact_mod_cast ha
  apply (mul_le_mul_iff_left₀ Boxes.positive).mp
  linarith only [l,h.1]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
variable {p : Model} {z : V}

theorem initial (hp : Parameters p) (hz : z ∈ domain) : Clear (input p z) := by
  have h := hp.fullInput hz
  have r (i : Site) := (h.real i (by rfl)).1
  have s (i : Site) := (h.imag i (by rfl)).1
  exact ⟨small ((r 0).sub (r 1)) (by unfold Small; decide +kernel),
    small ((s 0).sub (s 1)) (by unfold Small; decide +kernel),
    large ((r 2).sub (r 0)) (by decide +kernel)⟩

theorem moved (hp : Parameters p) (hz : z ∈ domain) : Clear (F p (input p z)) := by
  have h := hp.fullInput hz
  have r (i : Site) := (h.turn_re i
    ((by decide +kernel : ∀ j : Site, (fr full j).ok = true) i)).1
  have s (i : Site) := (h.turn_im i
    ((by decide +kernel : ∀ j : Site, (fi full j).ok = true) i)).1
  exact ⟨small ((r 0).sub (r 1)) (by unfold Small; decide +kernel),
    small ((s 0).sub (s 1)) (by unfold Small; decide +kernel),
    large ((r 2).sub (r 0)) (by decide +kernel)⟩

theorem reflected {x : Triad} (h : Clear x) : Clear (mirror x) := by
  refine ⟨h.1,?_,h.2.2⟩
  simp only [mirror,Complex.conj_im,neg_sub_neg,abs_sub_comm (x 1).im]
  exact h.2.1

theorem separation {x : Triad} (h : Clear x) : ¬ equisided x := by
  have s (r : ℝ) (hr : |r| ≤ 1/10) : r*r ≤ 1/100 := by
    nlinarith only [abs_le.mp hr]
  have a := s _ h.1
  have b := s _ h.2.1
  have c := h.2.2
  intro e
  have f := e.1
  simp only [d2,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at f
  nlinarith only [f,a,b,c,sq_nonneg ((x 0).im-(x 2).im)]

end TriOctagon.CycleBoxes
