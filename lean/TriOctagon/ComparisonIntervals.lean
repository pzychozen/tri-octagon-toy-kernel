module

public import TriOctagon.ComparisonDistance

/-! HISTORY §7. Exact predicates used in the optional record checks.
These lemmas work on mathematical inputs, independently of parsing. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Comparison
open Historical Readouts

/-- Testing a length against a symmetric absolute error, including
the case where the lower endpoint crosses zero. -/
theorem interval_test {d a e : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (he : 0 ≤ e) :
    |d-a| ≤ e ↔ (max 0 (a-e))^2 ≤ d^2 ∧ d^2 ≤ (a+e)^2 := by
  rw [abs_le,sq_le_sq₀ (le_max_left _ _) hd,sq_le_sq₀ hd (add_nonneg ha he),max_le_iff]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨⟨hd,by linarith⟩,by linarith⟩
  · rintro ⟨⟨_,hl⟩,hu⟩
    exact ⟨by linarith,by linarith⟩

/-- Bound the squared optimal cost by real polynomial inequalities.
Squaring an unchecked negative lower endpoint would reject valid data. -/
theorem aligned_test (x y : Tri) (lo hi : ℝ) :
    let s := intensity x + intensity y
    let q := 4*Complex.normSq (inner x y)
    (lo ≤ aligned x y ^ 2 ∧ aligned x y ^ 2 ≤ hi) ↔
      lo ≤ s ∧ (s-lo)^2 ≥ q ∧ q ≥ (max 0 (s-hi))^2 := by
  intro s q
  let r := 2*‖inner x y‖
  have hr : 0 ≤ r := by unfold r; positivity
  have hq : q = r^2 := by
    rw [show q = 4*Complex.normSq (inner x y) by rfl,Complex.normSq_eq_norm_sq]
    unfold r
    ring
  have hd : aligned x y ^ 2 = s-r := Real.sq_sqrt (best_nonneg x y)
  rw [hd,hq,ge_iff_le,ge_iff_le,sq_le_sq₀ (le_max_left _ _) hr,max_le_iff]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨by linarith, pow_le_pow_left₀ hr (by linarith) 2, hr, by linarith⟩
  · rintro ⟨hs,h₁,_,h₂⟩
    rw [sq_le_sq₀ hr (sub_nonneg.mpr hs)] at h₁
    exact ⟨by linarith,by linarith⟩

/-- One test in the 32-increment window. The right hand norm belongs
to the new sample. No square root is required to compare the sides. -/
theorem increment_test {d r e : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) (he : 0 ≤ e) :
    let x := d^2 - e^2*(1+r^2)
    d ≤ e*(1+r) ↔ x ≤ 0 ∨ x^2 ≤ 4*e^4*r^2 := by
  intro x
  have hx : x = d^2 - e^2*(1+r^2) := rfl
  have h : 0 ≤ 2*e^2*r := by positivity
  rw [← sq_le_sq₀ hd (show 0 ≤ e*(1+r) by positivity),
    show 4*e^4*r^2 = (2*e^2*r)^2 by ring]
  by_cases h₁ : x ≤ 0
  · exact iff_of_true (by nlinarith) (Or.inl h₁)
  · rw [or_iff_right h₁,sq_le_sq₀ (le_of_not_ge h₁) h]
    constructor <;> intro <;> linarith

/-- A rounded value at three significant digits is not a strict upper
bound for a one-unit binary64 gap at 1. -/
theorem terminal_rounding :
    (2.22:ℝ)/10^16 < 1/2^52 ∧ (1:ℝ)/2^52 < 2.23/10^16 := by norm_num

end TriOctagon.Comparison
