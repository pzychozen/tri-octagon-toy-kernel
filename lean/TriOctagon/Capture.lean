module

public import TriOctagon.Turning
public import TriOctagon.StrictCone
public import TriOctagon.TurnOpen

/-! The exact 50-step chain connects the original early turn to
the open entrance of the coherent domain at the same coefficients. -/
@[expose] public section
namespace TriOctagon.Capture
open Enclose Turning Boxes Native Bearings StrictCone

def cone (a : Cell) : Bool :=
  let x := minus (times (int 987395) a.1) (times (int (-158274)) a.2)
  let y := plus (times (int 987395) a.2) (times (int (-158274)) a.1)
  decide (81*S < 100*(size a).lo ∧ 100*(size a).hi < 121*S ∧ 8*y.hi < x.lo ∧ -8*y.lo < x.lo)
def terminal (v : V) := cone v.1 && cone v.2.1 && cone v.2.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem checked : (verify 50 && terminal (line 50)) = true := by decide +kernel

theorem passes {a : Cell} {z : ℂ} (ha : Holds a z) (h : cone a) :
    (9/10:ℝ)^2 < ‖z‖^2 ∧ ‖z‖^2 < (11/10:ℝ)^2 ∧ 8*|(m*z).im| < (m*z).re := by
  let x := minus (times (int 987395) a.1) (times (int (-158274)) a.2)
  let y := plus (times (int 987395) a.2) (times (int (-158274)) a.1)
  have hx : In x (m*z).re := by
    simpa [x,Complex.mul_re,m] using
      (((exactInt 987395).mul ha.1).sub ((exactInt (-158274)).mul ha.2))
  have hy : In y (m*z).im := by
    simpa [y,Complex.mul_im,m] using
      (((exactInt 987395).mul ha.2).add ((exactInt (-158274)).mul ha.1))
  have hb : 81*S < 100*(size a).lo ∧ 100*(size a).hi < 121*S ∧
      8*y.hi < x.lo ∧ -8*y.lo < x.lo := of_decide_eq_true h
  have h₁ : 81*(S:ℝ) < 100*(size a).lo := by exact_mod_cast hb.1
  have h₂ : 100*((size a).hi:ℝ) < 121*S := by exact_mod_cast hb.2.1
  have h₃ : 8*(y.hi:ℝ) < x.lo := by exact_mod_cast hb.2.2.1
  have h₄ : -8*(y.lo:ℝ) < x.lo := by exact_mod_cast hb.2.2.2
  refine ⟨?_,?_,?_⟩
  · apply (mul_lt_mul_iff_left₀ positive).mp
    linarith [ha.size_bound.1]
  · apply (mul_lt_mul_iff_left₀ positive).mp
    linarith [ha.size_bound.2]
  · apply (mul_lt_mul_iff_left₀ positive).mp
    rcases le_total 0 (m*z).im with hp|hp
    · rw [abs_of_nonneg hp]; linarith [hx.1,hy.2]
    · rw [abs_of_nonpos hp]; linarith [hx.1,hy.1]

theorem entrance : inside (phaseStep^[50] initial) := by
  obtain ⟨hv,ht⟩ := Bool.and_eq_true_iff.mp checked
  simp only [terminal,Bool.and_eq_true] at ht
  intro i
  apply passes (enclose hv i)
  generalize Turning.line 50 = row at ht ⊢
  rcases three i with rfl|rfl|rfl
  · exact ht.1.1
  · exact ht.1.2
  · exact ht.2

theorem all_regular (n : ℕ) (hn : n < 50) (i : ZMod 3) :
    pre (1/10) (1/60) phaseWells (phaseStep^[n] initial) i ≠ 0 :=
  regular (Bool.and_eq_true_iff.mp checked).1 n hn i

theorem narrow {x : State 3} (hx : inside x) :
    Arc x (-m.arg-1/8) (-m.arg+1/8) := by
  intro i
  obtain ⟨hl,hh⟩ := StrictCone.lift hx i
  have h := abs_lt.mp (hh.trans (Real.arctan_lt_self (by norm_num)))
  exact ⟨θ (x i),⟨by linarith,by linarith⟩,hl⟩

theorem original : Admitted (phaseStep^[50] initial) := admitted entrance

theorem turns : 1/100 < TurnOpen.turn initial :=
  lt_of_lt_of_le (by norm_num : (1:ℝ)/100 < 0.0110760731) bounds.2.2.2.2.1

theorem nearby : ∃ U : Set (State 3), IsOpen U ∧ initial ∈ U ∧ ∀ y ∈ U,
    1/100 < TurnOpen.turn y ∧ inside (phaseStep^[50] y) ∧
    ∀ n : ℕ, n < 50 → ∀ i, pre (1/10) (1/60) phaseWells (phaseStep^[n] y) i ≠ 0 :=
  TurnOpen.neighborhood_above isOpen_inside turns entrance all_regular

end TriOctagon.Capture
