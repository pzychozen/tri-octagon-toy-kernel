module

public import TriOctagon.DigitInputs

/-!
# Raw contributions and positive canonical pairs

All depths count from the integer digit at zero. Convolution is performed
before carrying. Each coefficient is a finite sum even for infinite streams.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Digits
open scoped Real

abbrev Stream := ℕ → ℕ
def conv (x y : Stream) (k : ℕ) := ∑ i ∈ Finset.range (k+1), x i * y (k-i)
def four (a b c d : Stream) := conv (conv a b) (conv c d)
def cut (x : Stream) (m i : ℕ) := if i ≤ m then x i else 0
def agree (m : ℕ) (a b : Stream) := ∀ i ≤ m, a i = b i

theorem conv_agree {a b c d : Stream} {m : ℕ} (ha : agree m a c) (hb : agree m b d) :
    agree m (conv a b) (conv c d) := by
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [ha i (by omega), hb (k-i) (by omega)]

theorem four_agree {a b c d w x y z : Stream} {m : ℕ}
    (ha : agree m a w) (hb : agree m b x) (hc : agree m c y) (hd : agree m d z) :
    agree m (four a b c d) (four w x y z) :=
  conv_agree (conv_agree ha hb) (conv_agree hc hd)

theorem permanent (a b c d : Stream) {k m : ℕ} (hk : k ≤ m) :
    four (cut a m) (cut b m) (cut c m) (cut d m) k = four a b c d k := by
  have h (x : Stream) : agree m (cut x m) x := fun _ hi => ite_eq_left hi
  exact four_agree (h a) (h b) (h c) (h d) k hk

def digit (x : ℝ) (i : ℕ) := ⌊x * 10^i⌋₊ % 10
def fromSix (n i : ℕ) := n / 10^(6-i) % 10
def coeff := four (digit π) (digit (Real.exp 1)) (digit phi) (digit gamma)
def weight (k : ℕ) := (coeff k : ℝ) / 10^k

theorem six_agree (x : ℝ) : agree 6 (digit x) (fromSix (firstSix x)) := by
  intro i hi
  rw [digit, fromSix, firstSix, ← Nat.floor_div_natCast]
  push_cast
  rw [show x * 10^6 / 10^(6-i) = x * 10^i by
    rw [div_eq_iff (by positivity), mul_assoc, ← pow_add, Nat.add_sub_of_le hi]]

def rawSix := four (fromSix 3141592) (fromSix 2718281) (fromSix 1618033) (fromSix 86994)

theorem coeff_agree : agree 6 coeff rawSix := by
  have h := four_agree (six_agree π) (six_agree (Real.exp 1)) (six_agree phi) (six_agree gamma)
  rw [prefixes.1,prefixes.2.1,prefixes.2.2.1,prefixes.2.2.2] at h
  exact h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem partial_coeff :
    rawSix 0 = 0 ∧ rawSix 1 = 0 ∧ rawSix 2 = 48 ∧ rawSix 3 = 508 ∧
    rawSix 4 = 1704 ∧ rawSix 5 = 3429 ∧ rawSix 6 = 7953 := by
  decide

theorem conv_le {x y : Stream} {k a b : ℕ}
    (ha : ∀ i ≤ k, x i ≤ a) (hb : ∀ i ≤ k, y i ≤ b) :
    conv x y k ≤ (k+1)*a*b := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (k+1), a*b := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul (ha i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hb _ (by omega))
    _ = _ := by simp [mul_assoc]

theorem coeff_le (k : ℕ) : coeff k ≤ (k+1)^3 * 9^4 := by
  have hp (x y : ℝ) (i : ℕ) (hi : i ≤ k) : conv (digit x) (digit y) i ≤ (k+1)*9*9 := by
    have hd (z : ℝ) (j : ℕ) (_ : j ≤ i) : digit z j ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    exact (conv_le (hd x) (hd y)).trans (by gcongr)
  exact (conv_le (hp π (Real.exp 1)) (hp phi gamma)).trans (le_of_eq (by ring))

theorem tail {k : ℕ} (hk : 7 ≤ k) : 1000*((k+1)^3*9^4) < 508*10^k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    have h : (k+2)^3 ≤ (2*(k+1))^3 := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ 10]
    calc
      _ ≤ 1000*((2*(k+1))^3*9^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = 8*(1000*((k+1)^3*9^4)) := by ring
      _ < 8*(508*10^k) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 10*(508*10^k) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring

theorem certified_weights :
    weight 2 = 0.48 ∧ weight 3 = 0.508 ∧ weight 4 = 0.1704 ∧
    weight 5 = 0.03429 ∧ weight 6 = 0.007953 := by
  obtain ⟨_,_,h₂,h₃,h₄,h₅,h₆⟩ := partial_coeff
  norm_num [weight,coeff_agree 2 (by decide),coeff_agree 3 (by decide),coeff_agree 4 (by decide),
    coeff_agree 5 (by decide),coeff_agree 6 (by decide),h₂,h₃,h₄,h₅,h₆]

theorem unique_max : weight 3 = 0.508 ∧ ∀ k, k ≠ 3 → weight k < weight 3 := by
  refine ⟨certified_weights.2.1,?_⟩
  intro k hn
  rw [certified_weights.2.1]
  by_cases hk : 7 ≤ k
  · have h : 1000 * coeff k < 508 * 10^k := (Nat.mul_le_mul_left _ (coeff_le k)).trans_lt (tail hk)
    rw [weight,show (0.508:ℝ) = 508/1000 by norm_num,div_lt_div_iff₀ (by positivity) (by norm_num),
      mul_comm _ (1000:ℝ)]
    exact_mod_cast h
  obtain ⟨h₂,_,h₄,h₅,h₆⟩ := certified_weights
  have h₀ : weight 0 = 0 := by rw [weight,coeff_agree 0 (by decide),partial_coeff.1]; norm_num
  have h₁ : weight 1 = 0 := by rw [weight,coeff_agree 1 (by decide),partial_coeff.2.1]; norm_num
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [h₀,h₁,h₂,h₄,h₅,h₆]

theorem canonical {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) (h : v ≤ 9) :
    1/19 ≤ (10*u-v)/(10*u+v) ∧ ((10*u-v)/(10*u+v) = 1/19 ↔ u = 1 ∧ v = 9) := by
  have hp : 0 < 10*u+v := by linarith
  rw [le_div_iff₀ hp,div_eq_iff hp.ne']
  constructor
  · linarith
  · constructor
    · intro he
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      norm_num

theorem anchor : (weight 2-weight 3)/(weight 2+weight 3) = -7/247 ∧ (7:ℝ)/247 < 1/19 := by
  norm_num [certified_weights.1,certified_weights.2.1]

def truncated (m k : ℕ) := (four (cut (digit π) m) (cut (digit (Real.exp 1)) m)
  (cut (digit phi) m) (cut (digit gamma) m) k : ℝ) / 10^k

theorem truncated_weight {m k : ℕ} (h : k ≤ m) : truncated m k = weight k := by
  rw [truncated, permanent _ _ _ _ h]
  rfl

theorem two_place : truncated 2 3 = 0.472 := by
  have he (x : ℝ) : agree 3 (cut (digit x) 2) (cut (fromSix (firstSix x)) 2) := by
    intro i hi
    rw [cut,cut,six_agree x i (by omega)]
  have h := four_agree (he π) (he (Real.exp 1)) (he phi) (he gamma) 3 (by decide)
  rw [prefixes.1,prefixes.2.1,prefixes.2.2.1,prefixes.2.2.2] at h
  have hf : four (cut (fromSix 3141592) 2) (cut (fromSix 2718281) 2)
      (cut (fromSix 1618033) 2) (cut (fromSix 86994) 2) 3 = 472 := by decide
  rw [truncated,h,hf]
  norm_num

theorem reversal :
    (truncated 2 2-truncated 2 3)/(truncated 2 2+truncated 2 3) = 1/119 ∧
    (weight 2-weight 3)/(weight 2+weight 3) = -7/247 := by
  rw [truncated_weight (le_refl 2),two_place,anchor.1,certified_weights.1]
  norm_num

end TriOctagon.Digits
