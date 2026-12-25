module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Rounding the scaled reciprocal of the positive square root.
If the real input times S lies between l and h, the reciprocal-root
enclosure uses h for the lower endpoint and l for the upper endpoint. -/
@[expose] public section

namespace TriOctagon.InverseRoot

def low (S n : ℤ) : ℤ := (Nat.sqrt ((S^3 / n).toNat) : ℤ)

theorem bracket {S n : ℤ} (hS : 0 < S) (hn : 0 < n) :
    low S n ^ 2 * n ≤ S^3 ∧ S^3 < (low S n + 1)^2 * n := by
  have hh := Int.toNat_of_nonneg (Int.ediv_nonneg (pow_nonneg hS.le 3) hn.le)
  obtain ⟨h₁,h₂⟩ := (Nat.eq_sqrt' (n := (S^3 / n).toNat)).mp rfl
  constructor
  · apply (Int.le_ediv_iff_mul_le hn).mp
    exact le_trans (by unfold low; exact_mod_cast h₁ : low S n ^ 2 ≤ (((S^3 / n).toNat) : ℤ)) hh.le
  · apply (Int.ediv_lt_iff_lt_mul hn).mp
    exact lt_of_le_of_lt hh.ge (by unfold low; exact_mod_cast h₂ :
      (((S^3 / n).toNat) : ℤ) < (low S n + 1)^2)

theorem bounds {S l h : ℤ} {x y : ℝ} (hS : 0 < S) (hl : 0 < l)
    (hx : (l:ℝ) ≤ x*S ∧ x*S ≤ (h:ℝ)) (hy : y^2 = x) (hp : 0 ≤ y) :
    (low S h:ℝ) ≤ y⁻¹*S ∧ y⁻¹*S ≤ ((low S l + 1 : ℤ):ℝ) := by
  have hs : 0 < (S:ℝ) := Int.cast_pos.mpr hS
  have hxS : 0 < x*S := lt_of_lt_of_le (Int.cast_pos.mpr hl) hx.1
  have hh : 0 < h := Int.cast_pos.mp (hxS.trans_le hx.2)
  have hn : y ≠ 0 := by
    intro he
    rw [← hy,he] at hxS
    simp at hxS
  have he : (y⁻¹*S)^2 * (x*S) = (S:ℝ)^3 := by
    rw [← hy]
    field_simp
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ hxS).mp
    rw [he]
    exact le_trans (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _))
      (by exact_mod_cast (bracket hS hh).1)
  · have hlp : 0 ≤ low S l := Int.natCast_nonneg _
    apply le_of_sq_le_sq _ (by positivity)
    apply (mul_le_mul_iff_left₀ hxS).mp
    rw [he]
    exact le_trans (by exact_mod_cast (bracket hS hl).2.le :
      (S:ℝ)^3 ≤ (((low S l + 1 : ℤ):ℝ))^2 * (l:ℝ))
      (mul_le_mul_of_nonneg_left hx.1 (sq_nonneg _))

end TriOctagon.InverseRoot
