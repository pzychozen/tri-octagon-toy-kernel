import TriOctagon.CriticalProjection
import VesicaFlight

/-! The quotient calculation follows TriOctagon.CriticalProjection at ee879ec.
The landing box and all comparisons with the trap are new. -/
namespace TriOctagon.VesicaProjection
open Flight
open Alternating (Tri Model anchor gauge)
open FlipArithmetic (Host)
open FlipJet (Mu)
open CriticalProjection (Site host col dot checked dot_bound)
open VesicaFlight (landing)
open scoped ComplexConjugate

def sample (i : Site) : C := if i = 0 then landing.1 else if i = 1 then landing.2.1 else landing.2.2
def rx (i : Site) := (sample i).1
def ix (i : Site) := (sample i).2
def ar := dot host rx
def ai := dot host ix
def normSq := plus (sq ar) (sq ai)
def den := root normSq
def real (i : Site) :=
  times (plus (times (rx i) ar) (times (ix i) ai)) (invert den)
def imag (i : Site) :=
  times (minus (times (ix i) ar) (times (rx i) ai)) (invert den)
def proj : Fin 5 → Box := ![minus (real 0) (host 0), minus (real 1) (host 1),
  minus (real 2) (host 2), dot (col false) imag, dot (col true) imag]

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem admissible : (∀ b i,
    (CriticalGrid.evaluate CriticalHost.scale CriticalHost.box (FlipJet.basisE b i)).ok = true) ∧
    0 ≤ normSq.lo ∧ 0 < den.lo := by decide +kernel

variable {p : Model} {y : Tri}

structure Data (p : Model) (y : Tri) : Prop where
  hx : Host p.u
  fx : Mu p.u p.u = p.u
  cover : Covers landing y

theorem Data.hosted (h : Data p y) (i : Site) : In (host i) (p.u i) :=
  checked h.hx h.fx (e:=.coord i) rfl

theorem Data.basis (h : Data p y) (b : Bool) (i : Site) :
    In (col b i) (BranchChart.basis p.u b i) := by
  rw [← FlipJet.basis_real]
  exact checked h.hx h.fx (admissible.1 b i)

theorem Data.entry (h : Data p y) (i : Site) : Contains (sample i) (y i) := by
  have sites : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases sites i with rfl|rfl|rfl
  · exact h.cover.1
  · exact h.cover.2.1
  · exact h.cover.2.2

theorem Data.anchor_re (h : Data p y) : In ar (anchor p y).re := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  simp only [anchor,he,Finset.sum_insert (by decide : (0:Site) ∉ ({1,2}:Finset Site)),
    Finset.sum_insert (by decide : (1:Site) ∉ ({2}:Finset Site)),Finset.sum_singleton]
  simp [← add_assoc]
  exact dot_bound (y:=fun i => (y i).re) (b:=rx) h.hosted (fun i => (h.entry i).1)

theorem Data.anchor_im (h : Data p y) : In ai (anchor p y).im := by
  rw [BranchChart.on_plane]
  exact dot_bound (y:=fun i => (y i).im) (b:=ix) h.hosted (fun i => (h.entry i).2)

theorem Data.norm (h : Data p y) : In den ‖anchor p y‖ := by
  simp only [Complex.norm_def,Complex.normSq_apply]
  exact radical ((h.anchor_re.mul h.anchor_re).add (h.anchor_im.mul h.anchor_im))
    admissible.2.1

theorem Data.nonzero (h : Data p y) : anchor p y ≠ 0 := by
  have hp := lt_of_lt_of_le (by exact_mod_cast admissible.2.2 : (0:ℝ) < den.lo) h.norm.1
  exact norm_ne_zero_iff.mp (pos_of_mul_pos_left hp positive.le).ne'

theorem Data.re (h : Data p y) (i : Site) : In (real i) (gauge p y i).re := by
  have he : (gauge p y i).re = ((y i).re*(anchor p y).re +
      (y i).im*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).re = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).1.mul h.anchor_re).add ((h.entry i).2.mul h.anchor_im)).mul
    (reciprocal h.norm admissible.2.2)

theorem Data.im (h : Data p y) (i : Site) : In (imag i) (gauge p y i).im := by
  have he : (gauge p y i).im = ((y i).im*(anchor p y).re -
      (y i).re*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).im = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).2.mul h.anchor_re).sub ((h.entry i).1.mul h.anchor_im)).mul
    (reciprocal h.norm admissible.2.2)

theorem Data.project (h : Data p y) (i : Fin 5) :
    In (proj i) (BranchChart.proj p.u (gauge p y) i) := by
  fin_cases i
  · exact (h.re 0).sub (h.hosted 0)
  · exact (h.re 1).sub (h.hosted 1)
  · exact (h.re 2).sub (h.hosted 2)
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis false) h.im
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis true) h.im

open StripEndpoint EntranceBox

def margin : Fin 5 → ℤ := ![1000000,1000000,1000000,100000,2000000]

theorem included : ∀ i,
    (endInt i - margin i)*S ≤ (proj i).lo*10^12 ∧
    (proj i).hi*10^12 ≤ (endInt i + margin i)*S := by decide +kernel

theorem Data.close (h : Data p y) (i : Fin 5) :
    |BranchChart.proj p.u (gauge p y) i - target i| ≤ (margin i:ℝ)/10^12 := by
  have hp : (0:ℝ) < 10^12 := by norm_num
  obtain ⟨hl,hu⟩ := h.project i
  let x := BranchChart.proj p.u (gauge p y) i
  have low : (endInt i:ℝ) - margin i ≤ x * 10^12 := by
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm x]
    exact le_trans (by exact_mod_cast (included i).1 :
      ((endInt i:ℝ) - margin i) * S ≤ (proj i).lo * (10:ℝ)^12)
      (mul_le_mul_of_nonneg_right hl hp.le)
  have high : x * 10^12 ≤ (endInt i:ℝ) + margin i := by
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm x]
    exact le_trans (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast (included i).2 :
        ((proj i).hi:ℝ) * (10:ℝ)^12 ≤ ((endInt i:ℝ) + margin i) * S)
  change |x - (endInt i:ℝ)/10^12| ≤ (margin i:ℝ)/10^12
  rw [abs_le]
  constructor <;> linarith only [low,high]

theorem Data.near (h : Data p y) {z : Strip.V} (ht : Tight z) :
    Near z (BranchChart.proj p.u (gauge p y)) radius := by
  intro i
  obtain ⟨hl,hu⟩ := abs_le.mp (ht.coord i)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.close i)
  rw [abs_le]
  fin_cases i <;> norm_num [wt,weights,radius,margin] at hl hu h₁ h₂ ⊢ <;>
    constructor <;> linarith only [hl,hu,h₁,h₂]

end TriOctagon.VesicaProjection
