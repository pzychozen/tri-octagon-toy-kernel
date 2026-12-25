module

public import TriOctagon.Splitting
public import TriOctagon.OperatorHistory

/-! SRG Origins §8.3, (28)–(29). We hold the incoming row fixed.
The mix and the diagnostic read the assigned frequencies separately. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TowerRow
open Splitting

def wave (ω p : ℝ) := 1 + 0.01*Real.sin (2*Real.pi*ω*p)
def active (n : ℕ) (mass : ℝ) : Prop := 0 < n ∧ 1/10000000000 ≤ mass
open Classical in
def mix (n : ℕ) (mass ω p β r avg extra : ℝ) : ℝ :=
  if active n mass then wave ω p * ((1-β)*r+β*avg) + extra else r

theorem skipped {n : ℕ} {mass : ℝ} (h : n = 0 ∨ mass < 1/10000000000)
    (ω p β r avg extra : ℝ) :
    mix n mass ω p β r avg extra = r := by
  rw [mix,ite_eq_right]
  rintro ⟨hn,hm⟩
  rcases h with h|h
  · exact hn.ne' h
  · exact h.not_ge hm

theorem inside_iff {n : ℕ} {mass : ℝ} (h : active n mass)
    (ω p β r avg extra : ℝ) :
    mix n mass ω p β r avg extra = wave ω p * ((1-β)*r+β*avg+extra) ↔
      Real.sin (2*Real.pi*ω*p) = 0 ∨ extra = 0 := by
  rw [mix,ite_eq_left h,wave,← sub_eq_zero,show
      (1+0.01*Real.sin (2*Real.pi*ω*p))*((1-β)*r+β*avg)+extra -
      (1+0.01*Real.sin (2*Real.pi*ω*p))*((1-β)*r+β*avg+extra) =
      (-0.01)*(Real.sin (2*Real.pi*ω*p)*extra) by ring]
  norm_num [mul_eq_zero]

/-- Normalized neighbor weights and additive matches on a constant incoming row.
An active positive addition does not preserve the constant at p = 0. -/
theorem constant_input {ι : Type*} (s : Finset ι) (w η : ι → ℝ) {mass : ℝ}
    (h : active s.card mass) (hw : ∑ i ∈ s, w i = 1) (he : 0 < ∑ i ∈ s, η i)
    (ω β r : ℝ) (hr : 0 < r) :
    r < mix s.card mass ω 0 β r (∑ i ∈ s, w i*r) (∑ i ∈ s, η i*r) := by
  rw [mix,ite_eq_left h,← Finset.sum_mul,← Finset.sum_mul,hw]
  simp only [wave,mul_zero,Real.sin_zero,add_zero,one_mul]
  linarith [mul_pos he hr]

def argument (ω : ℝ) := 2*(Real.log (ω/Ω)/Real.log φ)+3

theorem domain {ω : ℝ} (h : 0 < ω) : 1 < argument ω ↔ lo < ω := by
  have hp : 0 < φ := by linarith only [phi_bounds.1]
  have hΩ : 0 < Ω := by norm_num [Ω]
  have he : 1 < argument ω ↔ -1 < Real.log (ω/Ω) / Real.log φ := by
    unfold argument; constructor <;> intro hh <;> linarith
  rw [he,lt_div_iff₀ log_bounds.1,neg_one_mul,← ratio_logs.2,
      Real.log_lt_log_iff (div_pos frequency_order.1 hΩ) (div_pos h hΩ),
      div_lt_div_iff_of_pos_right hΩ]

theorem band (n : ℕ) : argument (Ω*φ^n) = 2*(n:ℝ)+3 := by
  have hΩ : Ω ≠ 0 := by norm_num [Ω]
  rw [argument,mul_div_cancel_left₀ _ hΩ,Real.log_pow,
    mul_div_cancel_right₀ _ log_bounds.1.ne']

theorem index_iff (m n : ℕ) : argument (Ω*φ^n) = 2*(m:ℝ)+1 ↔ m = n+1 := by
  rw [band]
  constructor
  · intro h
    have hm : (m:ℝ) = (n:ℝ)+1 := by linarith
    exact_mod_cast hm
  · rintro rfl
    push_cast
    ring

theorem boundary : argument lo = 1 ∧
    ∀ n : ℕ, 1.01 < argument (Ω*φ^n) := by
  constructor
  · rw [argument,ratio_logs.2,neg_div,div_self log_bounds.1.ne']
    norm_num
  · intro n
    rw [band]
    linarith [Nat.cast_nonneg (α:=ℝ) n]

end TriOctagon.TowerRow
