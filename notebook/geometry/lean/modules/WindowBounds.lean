import VesicaFirst

/-! Parameterized variant of the Vesica recognition proof, applied below to
a new rational witness. Bounds for positive and negative decisions are strict
membership tests in the original U+ box. -/
namespace TriOctagon.WindowBounds
open Flight hiding den
open Alternating (Tri Model anchor gauge)
open FlipArithmetic (Host)
open FlipJet (Mu)
open CriticalProjection (Site host col dot checked dot_bound)
open VesicaMiss
open scoped ComplexConjugate

def real (side : Row) (i : Site) :=
  times (plus (times ((rx side) i) (ar side)) (times ((ix side) i) (ai side))) (invert (den side))
def proj (side : Row) : Fin 5 → Box := ![minus ((real side) 0) (host 0), minus ((real side) 1) (host 1),
  minus ((real side) 2) (host 2), dot (col false) (imag side), dot (col true) (imag side)]

set_option maxRecDepth 2400
set_option maxHeartbeats 350000

variable {side : Row} {p : Model} {y : Tri}

structure Data (side : Row) (p : Model) (y : Tri) : Prop where
  hx : Host p.u
  fx : Mu p.u p.u = p.u
  cover : Covers side y ∧ 0 ≤ (normSq side).lo ∧ 0 < (den side).lo

theorem Data.hosted (h : Data side p y) (i : Site) : In (host i) (p.u i) :=
  checked h.hx h.fx (e:=.coord i) rfl

theorem Data.basis (h : Data side p y) (b : Bool) (i : Site) :
    In (col b i) (BranchChart.basis p.u b i) := by
  rw [← FlipJet.basis_real]
  exact checked h.hx h.fx (CriticalProjection.admissible.1 b i)

theorem Data.entry (h : Data side p y) (i : Site) : Contains ((sample side) i) (y i) := by
  have sites : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases sites i with rfl|rfl|rfl
  · exact h.cover.1.1
  · exact h.cover.1.2.1
  · exact h.cover.1.2.2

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
    h.cover.2.1

theorem Data.nonzero (h : Data side p y) : anchor p y ≠ 0 := by
  have hp := lt_of_lt_of_le (by exact_mod_cast h.cover.2.2 : (0:ℝ) < (den side).lo) h.norm.1
  exact norm_ne_zero_iff.mp (pos_of_mul_pos_left hp positive.le).ne'

theorem Data.re (h : Data side p y) (i : Site) : In ((real side) i) (gauge p y i).re := by
  have he : (gauge p y i).re = ((y i).re*(anchor p y).re +
      (y i).im*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).re = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).1.mul h.anchor_re).add ((h.entry i).2.mul h.anchor_im)).mul
    (reciprocal h.norm h.cover.2.2)

theorem Data.im (h : Data side p y) (i : Site) : In ((imag side) i) (gauge p y i).im := by
  have he : (gauge p y i).im = ((y i).im*(anchor p y).re -
      (y i).re*(anchor p y).im) * ‖anchor p y‖⁻¹ := by
    change (conj (anchor p y / (‖anchor p y‖ : ℂ)) * y i).im = _
    simp [div_eq_mul_inv,← Complex.ofReal_inv]
    ring
  rw [he]
  exact (((h.entry i).2.mul h.anchor_re).sub ((h.entry i).1.mul h.anchor_im)).mul
    (reciprocal h.norm h.cover.2.2)

theorem Data.project (h : Data side p y) (i : Fin 5) :
    In ((proj side) i) (BranchChart.proj p.u (gauge p y) i) := by
  fin_cases i
  · exact (h.re 0).sub (h.hosted 0)
  · exact (h.re 1).sub (h.hosted 1)
  · exact (h.re 2).sub (h.hosted 2)
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis false) h.im
  · exact dot_bound (y:=fun j => (gauge p y j).im) (h.basis true) h.im

open StripEndpoint (Up U scaleM3)
set_option exponentiation.threshold 310

def accepts (a : Row) := decide (∀ i, (U i).1*S < (proj a i).lo*2^306 ∧
    (proj a i).hi*2^306 < (U i).2*S)

def rejects (a : Row) := decide (∃ i, (proj a i).hi*2^306 ≤ (U i).1*S ∨
    (U i).2*S ≤ (proj a i).lo*2^306)

theorem Data.up (h : Data side p y) (ha : accepts side = true) : Up (BranchChart.proj p.u (gauge p y)) := by
  unfold accepts at ha
  have ha := of_decide_eq_true ha
  intro i
  have hn : scaleM3 = ((2^306:ℤ):ℝ) := by norm_num [scaleM3]
  have hp : (0:ℝ) < ((2^306:ℤ):ℝ) := by positivity
  rw [hn]
  obtain ⟨hl,hu⟩ := h.project i
  constructor <;> apply (mul_lt_mul_iff_left₀ positive).mp <;>
    rw [mul_right_comm (BranchChart.proj p.u (gauge p y) i)]
  · exact lt_of_lt_of_le (by exact_mod_cast (ha i).1 :
      ((U i).1:ℝ)*S < (proj side i).lo*((2^306:ℤ):ℝ))
      (mul_le_mul_of_nonneg_right hl hp.le)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast (ha i).2 :
        ((proj side i).hi:ℝ)*((2^306:ℤ):ℝ) < (U i).2*(S:ℝ))


theorem Data.out (h : Data side p y) (ha : rejects side = true) :
    ¬Up (BranchChart.proj p.u (gauge p y)) := by
  unfold rejects at ha
  have ha := of_decide_eq_true ha
  obtain ⟨i,hb⟩ := ha
  intro hc
  have hh := hc i
  have he : scaleM3 = ((2^306:ℤ):ℝ) := by norm_num [scaleM3]
  have hp : (0:ℝ) < ((2^306:ℤ):ℝ) := by positivity
  rw [he] at hh
  obtain ⟨hl,hu⟩ := h.project i
  rcases hb with ha|ha
  · apply (not_le.mpr hh.1)
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm]
    exact le_trans (mul_le_mul_of_nonneg_right hu hp.le)
      (by exact_mod_cast ha : ((proj side i).hi:ℝ) * ((2^306:ℤ):ℝ) ≤ ((U i).1:ℝ) * S)
  · apply (not_le.mpr hh.2)
    apply (mul_le_mul_iff_left₀ positive).mp
    rw [mul_right_comm (BranchChart.proj p.u (gauge p y) i)]
    exact le_trans (by exact_mod_cast ha : ((U i).2:ℝ) * S ≤ ((proj side i).lo:ℝ) * ((2^306:ℤ):ℝ))
      (mul_le_mul_of_nonneg_right hl hp.le)

def ok (a : Row) := decide (0 ≤ (normSq a).lo ∧ 0 < (den a).lo)
def test : ℕ → Row → Bool
  | 0,a => ok a && accepts a
  | n+1,a => ok a && rejects a && decide (Accept a) && test n (update a)

open VesicaFirst (First Misses)
open VesicaPair (Recognized)
open Alternating (F paper)
variable {u : BranchChart.U} {m μ : ℝ}

theorem verify (hu : Host u) (fx : Mu u u = u) (hl : In lambda (paper u m μ).l)
    (n : ℕ) (hc : Covers side y) (he : test n side = true) : First (paper u m μ) n y := by
  induction n generalizing side y with
  | zero =>
    simp only [test,ok,Bool.and_eq_true,decide_eq_true_eq] at he
    have d : Data side (paper u m μ) y := ⟨hu,fx,hc,he.1⟩
    exact ⟨⟨d.nonzero,d.up he.2⟩,fun _ hk => by omega⟩
  | succ n ih =>
    simp only [test,ok,Bool.and_eq_true,decide_eq_true_eq] at he
    have d : Data side (paper u m μ) y := ⟨hu,fx,hc,he.1.1.1⟩
    have q := ih (one hc hl he.1.2) he.2
    refine ⟨?_,?_⟩
    · rw [Recognized,Function.iterate_succ_apply]
      exact q.1
    intro k hk
    cases k with
    | zero => exact ⟨d.nonzero,d.out he.1.1.2⟩
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact q.2 k (by omega)
end TriOctagon.WindowBounds
