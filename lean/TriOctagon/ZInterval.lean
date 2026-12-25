module

public import TriOctagon.Turning

/-! Directed rounding for the four-step Z certificate. -/
@[expose] public section
namespace TriOctagon.ZInterval
open Boxes

def power (u : Box) : ℕ → Box
  | 0 => int 1
  | n+1 => times (power u n) u
def lowerRoot (n : ℤ) := (Nat.sqrt ((n*S).toNat) : ℤ)
def root (u : Box) : Box := ⟨lowerRoot u.lo, lowerRoot u.hi + 1⟩
def invert (u : Box) : Box := ⟨S^2/u.hi,S^2/u.lo+1⟩
def neg (u : Box) := minus (int 0) u
def pad (a : Box) := plus a ⟨-10^22,10^22⟩
def smallError (a : Box) := plus a ⟨-10^21,10^21⟩

variable {u : Box} {x y : ℝ}
theorem pow (hx : In u x) (n : ℕ) : In (power u n) (x^n) := by
  induction n with
  | zero => simpa [power] using exactInt 1
  | succ n ih => rw [power,pow_succ]; exact ih.mul hx

theorem negative (hx : In u x) : In (neg u) (-x) := by
  simpa [neg] using (exactInt 0).sub hx

theorem nearby (hx : In u x) (h : |y-x| ≤ 1/10^8) : In (pad u) y := by
  have hi : In ⟨-10^22,10^22⟩ (y-x) := by
    norm_num [In,S]
    constructor <;> linarith [abs_le.mp h]
  simpa [pad] using hx.add hi

theorem widen (hx : In u x) (h : |y-x| ≤ 1/10^9) : In (smallError u) y := by
  have hi : In ⟨-10^21,10^21⟩ (y-x) := by
    norm_num [In,S]
    constructor <;> linarith [abs_le.mp h]
  simpa [smallError] using hx.add hi

theorem sqrtBracket {n : ℤ} (hn : 0 ≤ n) :
    lowerRoot n ^ 2 ≤ n*S ∧ n*S < (lowerRoot n+1)^2 := by
  have hh := Int.toNat_of_nonneg (mul_nonneg hn Boxes.pos.le)
  obtain ⟨h₁,h₂⟩ := (Nat.eq_sqrt' (n := (n*S).toNat)).mp rfl
  exact ⟨le_trans (by unfold lowerRoot; exact_mod_cast h₁ : lowerRoot n ^ 2 ≤ ((n*S).toNat:ℤ)) hh.le,
    lt_of_le_of_lt hh.ge (by unfold lowerRoot; exact_mod_cast h₂ :
      ((n*S).toNat:ℤ) < (lowerRoot n + 1)^2)⟩

theorem radical (hx : In u x) (hl : 0 ≤ u.lo) : In (root u) (Real.sqrt x) := by
  have he : (0:ℝ) ≤ u.lo := by exact_mod_cast hl
  have hn := he.trans hx.1
  have hu : 0 ≤ u.hi := by exact_mod_cast hn.trans hx.2
  have hp := nonneg_of_mul_nonneg_left hn positive
  have ha : (Real.sqrt x*S)^2 = x*S*S := by rw [mul_pow,Real.sq_sqrt hp];ring
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) positive.le)
    rw [ha]
    exact le_trans (by unfold root; exact_mod_cast (sqrtBracket hl).1 :
      ((root u).lo:ℝ)^2 ≤ u.lo*(S:ℝ)) (mul_le_mul_of_nonneg_right hx.1 positive.le)
  · have : (0:ℤ) ≤ (root u).hi := by unfold root lowerRoot; dsimp; positivity
    apply le_of_sq_le_sq _ (by exact_mod_cast this)
    rw [ha]
    refine le_trans (mul_le_mul_of_nonneg_right hx.2 positive.le) ?_
    unfold root
    exact_mod_cast (sqrtBracket hu).2.le

theorem reciprocal (hx : In u x) (hl : 0 < u.lo) : In (invert u) x⁻¹ := by
  have hn := (show (0:ℝ) < u.lo by exact_mod_cast hl).trans_le hx.1
  have hh : 0 < u.hi := by exact_mod_cast hn.trans_le hx.2
  have hp := pos_of_mul_pos_left hn positive.le
  have eq : x⁻¹*S*(x*S) = (S:ℝ)^2 := by field_simp
  have h0 : (0:ℤ) ≤ (invert u).lo := Int.ediv_nonneg (sq_nonneg _) hh.le
  have h1 : (0:ℤ) ≤ (invert u).hi := add_nonneg (Int.ediv_nonneg (sq_nonneg _) hl.le) (by decide)
  constructor
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans (mul_le_mul_of_nonneg_left hx.2 (by exact_mod_cast h0 : (0:ℝ) ≤ (invert u).lo)) ?_
    simp only [invert]
    exact_mod_cast Int.ediv_mul_le (S^(2:ℕ)) hh.ne'
  · apply (mul_le_mul_iff_left₀ hn).mp
    rw [eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx.1 (by exact_mod_cast h1 : (0:ℝ) ≤ (invert u).hi))
    simp only [invert]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self (S^(2:ℕ)) hl).le

def sine (a : Box) := smallError (plus (minus (plus (minus a (over (power a 3) 6))
  (over (power a 5) 120)) (over (power a 7) 5040)) (over (power a 9) 362880))
def cosine (a : Box) := smallError (plus (minus (plus (minus (int 1) (over (power a 2) 2))
  (over (power a 4) 24)) (over (power a 6) 720)) (over (power a 8) 40320))

theorem sinBound (hx : In u x) (hs : |x| ≤ 0.35) : In (sine u) (Real.sin x) := by
  have h := Real.abs_sin_sub_sum_range_le (hs.trans (by norm_num)) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold sine
  apply ZInterval.widen ((((hx.sub ((pow hx 3).div (by decide))).add
    ((pow hx 5).div (by decide))).sub ((pow hx 7).div (by decide))).add
      ((pow hx 9).div (by decide)))
  push_cast
  refine le_trans ?_ (show |x|^11/39916800 ≤ 1/10^9 from ?_)
  · convert h using 1; congr 2; ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 11)
      (by norm_num : (0:ℝ) ≤ 39916800)).trans (by norm_num)

theorem cosBound (hx : In u x) (hs : |x| ≤ 0.35) : In (cosine u) (Real.cos x) := by
  have h := Real.abs_cos_sub_sum_range_le (hs.trans (by norm_num)) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  unfold cosine
  apply ZInterval.widen (((((exactInt 1).sub ((pow hx 2).div (by decide))).add
    ((pow hx 4).div (by decide))).sub ((pow hx 6).div (by decide))).add
      ((pow hx 8).div (by decide)))
  push_cast
  refine le_trans ?_ (show |x|^10/3628800 ≤ 1/10^9 from ?_)
  · convert h using 1; congr 2; ring
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hs 10)
      (by norm_num : (0:ℝ) ≤ 3628800)).trans (by norm_num)

end TriOctagon.ZInterval
