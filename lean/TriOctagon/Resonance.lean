module

public import TriOctagon.Native
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Supplement F, section 18. The exponent quantifier has no cutoff. -/
@[expose] public section
namespace TriOctagon.Resonance
noncomputable section

def m : ℝ := 9/10
def r : ℝ := 3/10
def b (l : ℝ) := (2/5)*(1-9*l)
def low : ℝ := -7/2187
def high : ℝ := 12579511/3600000000

def Resonates (l : ℝ) :=
  ∃ i j k u v : ℕ, 2 ≤ i+j+k+u+v ∧
    m^i * r^j * r^k * b l^u * b l^v ∈ ({m,r,b l} : Set ℝ)

theorem window (l : ℝ) : low < l ∧ l < high ↔ m^9 < b l ∧ b l < 100/243 := by
  norm_num [low,high,b,m]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem powers {i j : ℕ} (h : i ≤ j) : m^j ≤ m^i :=
  pow_le_pow_of_le_one (by norm_num [m]) (by norm_num [m]) h

theorem pure {t : ℝ} (hl : m^9 < t) (hu : t < 100/243) {i : ℕ} (hi : 2 ≤ i) :
    m^i ≠ m ∧ m^i ≠ r ∧ m^i ≠ t := by
  refine ⟨((powers hi).trans_lt (by norm_num [m] : m^2 < m)).ne,?_,?_⟩
  · rcases le_or_gt i 11 with h|h
    · exact ((by norm_num [m,r] : r < m^11).trans_le (powers h)).ne'
    · exact ((powers (show 12 ≤ i by omega)).trans_lt (by norm_num [m,r] : m^12 < r)).ne
  · rcases le_or_gt i 8 with h|h
    · exact ((hu.trans (by norm_num [m] : (100:ℝ)/243 < m^8)).trans_le (powers h)).ne'
    · exact ((powers (show 9 ≤ i by omega)).trans_lt hl).ne

theorem mixed {t : ℝ} (hl : m^9 < t) (hu : t < 100/243) (i : ℕ) :
    m^i * t ≠ r := by
  have ht := (show 0 < m^9 by norm_num [m]).trans hl
  rcases le_or_gt i 2 with h|h
  · have hg := mul_le_mul_of_nonneg_right (powers h) ht.le
    have hm : r < m^2*t := by norm_num [m,r] at hl ⊢; linarith
    exact (hm.trans_le hg).ne'
  · have hg := mul_le_mul_of_nonneg_right (powers (show 3 ≤ i by omega)) ht.le
    have hm : m^3*t < r := by norm_num [m,r]; linarith
    exact (hg.trans_lt hm).ne

theorem all_degrees {t : ℝ} (hl : m^9 < t) (hu : t < 100/243) (i j k : ℕ)
    (hn : 2 ≤ i+j+k) :
    m^i*r^j*t^k ≠ m ∧ m^i*r^j*t^k ≠ r ∧ m^i*r^j*t^k ≠ t := by
  have hr : 0 < r := by norm_num [r]
  have hm : 0 < m := by norm_num [m]
  have hrt : r < t := (by norm_num [r,m] : r < m^9).trans hl
  have ht := hr.trans hrt
  have htm := hu.trans (show (100:ℝ)/243 < m by norm_num [m])
  have hmo : m < 1 := by norm_num [m]
  have hto := htm.trans hmo
  have hro := hrt.trans hto
  have small {y : ℝ} (hy : y < r) : y ≠ m ∧ y ≠ r ∧ y ≠ t :=
    ⟨(hy.trans (hrt.trans htm)).ne,hy.ne,(hy.trans hrt).ne⟩
  have h1 : m^i ≤ 1 := pow_le_one₀ hm.le hmo.le
  cases j with
  | succ j =>
    apply small
    have h3 : r^j ≤ 1 := pow_le_one₀ hr.le hro.le
    have hp : m^i * r^j * t^k < 1 := by
      have h4 := (mul_le_of_le_one_left (pow_nonneg hr.le j) h1).trans h3
      rcases eq_or_ne k 0 with rfl|hk
      · rw [pow_zero,mul_one]
        rcases eq_or_ne j 0 with rfl|hj
        · rw [pow_zero,mul_one]
          exact pow_lt_one₀ hm.le hmo (by omega)
        · exact (mul_le_of_le_one_left (by positivity) h1).trans_lt (pow_lt_one₀ hr.le hro hj)
      · exact (mul_le_of_le_one_left (by positivity) h4).trans_lt (pow_lt_one₀ ht.le hto hk)
    rw [pow_succ,show m^i*(r^j*r)*t^k = m^i*r^j*t^k*r by ring]
    exact mul_lt_of_lt_one_left hr hp
  | zero =>
    rw [pow_zero,mul_one]
    cases k with
    | zero => rw [pow_zero,mul_one]; exact pure hl hu (by omega)
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one]
        have h₁ : m^i*t < t := mul_lt_of_lt_one_left ht (pow_lt_one₀ hm.le hmo (by omega))
        exact ⟨(h₁.trans htm).ne,mixed hl hu i,h₁.ne⟩
      | succ k =>
        apply small
        apply (mul_le_of_le_one_left (by positivity) h1).trans_lt
        apply (pow_le_pow_of_le_one ht.le hto.le (show 2 ≤ k.succ.succ by omega)).trans_lt
        exact (pow_lt_pow_left₀ hu ht.le (by decide : (2:ℕ) ≠ 0)).trans (by norm_num [r])

theorem clear {l : ℝ} (hl : low < l) (hu : l < high) : ¬ Resonates l := by
  obtain ⟨h₁,h₂⟩ := (window l).mp ⟨hl,hu⟩
  rintro ⟨i,j,k,u,v,hn,he⟩
  have h := all_degrees h₁ h₂ i (j+k) (u+v) (by omega)
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc] at h
  rcases he with e|e|e
  · exact h.1 e
  · exact h.2.1 e
  · exact h.2.2 e

theorem boundaries : Resonates low ∧ Resonates high := by
  constructor
  · refine ⟨3,0,0,1,0,by decide,Or.inr (Or.inl ?_)⟩
    norm_num [m,r,b,low]
  · refine ⟨9,0,0,0,0,by decide,Or.inr (Or.inr ?_)⟩
    change m^9 * r^0 * r^0 * b high^0 * b high^0 = b high
    norm_num [m,r,b,high]

theorem historical : ¬ Resonates 0 ∧ ¬ Resonates (1/1000) ∧ b (1/1000) = 991/2500 :=
  ⟨clear (by norm_num [low]) (by norm_num [high]),
    clear (by norm_num [low]) (by norm_num [high]),by norm_num [b]⟩

end
end TriOctagon.Resonance
