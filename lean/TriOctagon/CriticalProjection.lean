module

public import TriOctagon.CriticalSeed
public import TriOctagon.FlightEndData

/-! Compute the exact index-300 gauge projection enclosure from six native
coordinate boxes. The phase is fixed by the actual evolving complex anchor. -/
@[expose] public section
namespace TriOctagon.CriticalProjection
open Flight
open Alternating (Tri Model anchor gauge)
open FlipArithmetic (Host E val)
open FlipJet (Mu)
open scoped ComplexConjugate

abbrev Site := ZMod 3

def narrow (e : E) : Box :=
  let a := (CriticalGrid.evaluate CriticalHost.scale CriticalHost.box e).v
  ⟨a.1/2^128,a.2/2^128+1⟩

def host (i : Site) := narrow (.coord i)
def col (b : Bool) (i : Site) := narrow (FlipJet.basisE b i)
def sample (i : Site) : C := if i = 0 then finish.1 else if i = 1 then finish.2.1 else finish.2.2
def rx (i : Site) := (sample i).1
def ix (i : Site) := (sample i).2
def dot (a b : Site → Box) :=
  plus (plus (times (a 0) (b 0)) (times (a 1) (b 1))) (times (a 2) (b 2))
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

theorem included : ∀ i, (EntranceBox.saved i).1*S ≤ (proj i).lo*2^273 ∧
    (proj i).hi*2^273 ≤ (EntranceBox.saved i).2*S := by decide +kernel

theorem checked {x : BranchChart.U} (hx : Host x) (fx : Mu x x = x)
    {e : E} (he : (CriticalGrid.evaluate CriticalHost.scale CriticalHost.box e).ok = true) :
    In (narrow e) (val x e) := by
  have h := CriticalGrid.sound CriticalHost.scale_pos (CriticalHost.bracket hx fx) e he
  have hs : (CriticalHost.scale:ℝ) = S * ((2^128:ℤ):ℝ) := by
    exact_mod_cast (by decide +kernel : CriticalHost.scale = S * (2^128:ℤ))
  rw [hs,← mul_assoc] at h
  exact CriticalGrid.outward (by decide +kernel : (0:ℤ) < 2^128) h

theorem dot_bound {a b : Site → Box} {x y : BranchChart.U}
    (hx : ∀ i, In (a i) (x i)) (hy : ∀ i, In (b i) (y i)) :
    In (dot a b) (BranchChart.dot x y) :=
  (((hx 0).mul (hy 0)).add ((hx 1).mul (hy 1))).add ((hx 2).mul (hy 2))

variable {p : Model} {y : Tri}

structure Data (p : Model) (y : Tri) : Prop where
  hx : Host p.u
  fx : Mu p.u p.u = p.u
  cover : Covers finish y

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

set_option exponentiation.threshold 280 in
theorem Data.saved (h : Data p y) : EntranceBox.X300 (BranchChart.proj p.u (gauge p y)) := by
  intro i
  have hn : EntranceBox.binary = ((2^273:ℤ):ℝ) := by norm_num [EntranceBox.binary]
  have hp : (0:ℝ) < ((2^273:ℤ):ℝ) := by positivity
  rw [hn]
  obtain ⟨hl,hu⟩ := h.project i
  constructor <;> apply (mul_le_mul_iff_left₀ positive).mp <;>
    rw [mul_right_comm (BranchChart.proj p.u (gauge p y) i)]
  · exact le_trans (by exact_mod_cast (included i).1 :
      ((EntranceBox.saved i).1:ℝ)*S ≤ (proj i).lo*((2^273:ℤ):ℝ))
      (mul_le_mul_of_nonneg_right hl hp.le)
  · exact le_trans (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast (included i).2 :
        ((proj i).hi:ℝ)*((2^273:ℤ):ℝ) ≤ (EntranceBox.saved i).2*(S:ℝ))

end TriOctagon.CriticalProjection
