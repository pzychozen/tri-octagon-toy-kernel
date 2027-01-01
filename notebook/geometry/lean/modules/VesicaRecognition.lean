import TriOctagon.CriticalProjection
import VesicaEntrance

/-! The quotient calculation follows TriOctagon.CriticalProjection at ee879ec.
The two early landing boxes and strict comparisons with U are new. -/
namespace TriOctagon.VesicaRecognition
open Flight
open Alternating (Tri Model anchor gauge)
open FlipArithmetic (Host)
open FlipJet (Mu)
open CriticalProjection (Site host col dot checked dot_bound)
open VesicaEntrance (goal)
open scoped ComplexConjugate

def sample (side : Bool) (i : Site) : C := if i = 0 then (goal side).1 else if i = 1 then (goal side).2.1 else (goal side).2.2
def rx (side : Bool) (i : Site) := ((sample side) i).1
def ix (side : Bool) (i : Site) := ((sample side) i).2
def ar (side : Bool) := dot host (rx side)
def ai (side : Bool) := dot host (ix side)
def normSq (side : Bool) := plus (sq (ar side)) (sq (ai side))
def den (side : Bool) := root (normSq side)
def real (side : Bool) (i : Site) :=
  times (plus (times ((rx side) i) (ar side)) (times ((ix side) i) (ai side))) (invert (den side))
def imag (side : Bool) (i : Site) :=
  times (minus (times ((ix side) i) (ar side)) (times ((rx side) i) (ai side))) (invert (den side))
def proj (side : Bool) : Fin 5 → Box := ![minus ((real side) 0) (host 0), minus ((real side) 1) (host 1),
  minus ((real side) 2) (host 2), dot (col false) (imag side), dot (col true) (imag side)]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem admissible (side : Bool) : (∀ b i,
    (CriticalGrid.evaluate CriticalHost.scale CriticalHost.box (FlipJet.basisE b i)).ok = true) ∧
    0 ≤ (normSq side).lo ∧ 0 < (den side).lo := by cases side <;> decide +kernel

variable {side : Bool} {p : Model} {y : Tri}

structure Data (side : Bool) (p : Model) (y : Tri) : Prop where
  hx : Host p.u
  fx : Mu p.u p.u = p.u
  cover : Covers (goal side) y

theorem Data.hosted (h : Data side p y) (i : Site) : In (host i) (p.u i) :=
  checked h.hx h.fx (e:=.coord i) rfl

theorem Data.basis (h : Data side p y) (b : Bool) (i : Site) :
    In (col b i) (BranchChart.basis p.u b i) := by
  rw [← FlipJet.basis_real]
  exact checked h.hx h.fx ((admissible side).1 b i)

theorem Data.entry (h : Data side p y) (i : Site) : Contains ((sample side) i) (y i) := by
  have sites : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases sites i with rfl|rfl|rfl
  · exact h.cover.1
  · exact h.cover.2.1
  · exact h.cover.2.2

theorem Data.anchor_re (h : Data side p y) : In (ar side) (anchor p y).re := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  simp only [anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
    Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton]
  simp [← add_assoc]
  exact dot_bound (y:=fun i => (y i).re) (b:=(rx side)) h.hosted (fun i => (h.entry i).1)

theorem Data.anchor_im (h : Data side p y) : In (ai side) (anchor p y).im := by
  rw [BranchChart.on_plane]
  exact dot_bound (y:=fun i => (y i).im) (b:=(ix side)) h.hosted (fun i => (h.entry i).2)

theorem Data.norm (h : Data side p y) : In (den side) ‖anchor p y‖ := by
  simp only [Complex.norm_def,Complex.normSq_apply]
  exact radical ((h.anchor_re.mul h.anchor_re).add (h.anchor_im.mul h.anchor_im))
    (admissible side).2.1

theorem Data.nonzero (h : Data side p y) : anchor p y ≠ 0 := by
  have hp := lt_of_lt_of_le (by exact_mod_cast (admissible side).2.2 : (0:ℝ) < (den side).lo) h.norm.1
  exact norm_ne_zero_iff.mp (pos_of_mul_pos_left hp positive.le).ne'

theorem Data.re (h : Data side p y) (i : Site) : In ((real side) i) (gauge p y i).re := by
  have he : (gauge p y i).re = ((y i).re*(anchor p y).re +
      (y i).im*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).re = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).1.mul h.anchor_re).add ((h.entry i).2.mul h.anchor_im)).mul
    (reciprocal h.norm (admissible side).2.2)

theorem Data.im (h : Data side p y) (i : Site) : In ((imag side) i) (gauge p y i).im := by
  have he : (gauge p y i).im = ((y i).im*(anchor p y).re -
      (y i).re*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).im = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).2.mul h.anchor_re).sub ((h.entry i).1.mul h.anchor_im)).mul
    (reciprocal h.norm (admissible side).2.2)

theorem Data.project (h : Data side p y) (i : Fin 5) :
    In ((proj side) i) (BranchChart.proj p.u (gauge p y) i) := by
  fin_cases i
  · exact (h.re 0).sub (h.hosted 0)
  · exact (h.re 1).sub (h.hosted 1)
  · exact (h.re 2).sub (h.hosted 2)
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis false) h.im
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis true) h.im

open StripEndpoint
set_option exponentiation.threshold 310

theorem included : ∀ b i, (U i).1*S < (proj b i).lo*2^306 ∧
    (proj b i).hi*2^306 < (U i).2*S := by decide +kernel

theorem Data.up (h : Data side p y) : Up (BranchChart.proj p.u (gauge p y)) := by
  intro i
  have hn : scaleM3 = ((2^306:ℤ):ℝ) := by norm_num [scaleM3]
  have hp : (0:ℝ) < ((2^306:ℤ):ℝ) := by positivity
  rw [hn]
  obtain ⟨hl,hu⟩ := h.project i
  constructor <;> apply (mul_lt_mul_iff_left₀ positive).mp <;>
    rw [mul_right_comm (BranchChart.proj p.u (gauge p y) i)]
  · exact lt_of_lt_of_le (by exact_mod_cast (included side i).1 :
      ((U i).1:ℝ)*S < (proj side i).lo*((2^306:ℤ):ℝ))
      (mul_le_mul_of_nonneg_right hl hp.le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast (included side i).2 :
        ((proj side i).hi:ℝ)*((2^306:ℤ):ℝ) < (U i).2*(S:ℝ))

end TriOctagon.VesicaRecognition
