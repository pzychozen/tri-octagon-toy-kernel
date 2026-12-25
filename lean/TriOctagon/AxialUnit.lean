module

public import TriOctagon.AxialExists

/-! A criterion that checks individual roundings against *every* point
of the binary grid, including those in other binades. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid

set_option exponentiation.threshold 1200

def quantum : ℝ := (2:ℝ)⁻¹^1074

theorem available : ∃ R, Rounds quantum R := binary_grid

/-- All grid points strictly above 1 are integer multiples of 2⁻⁵². -/
theorem above {a : ℝ} (ha : Grid quantum a) (h : 1 < a) :
    ∃ n : ℤ, a * 2^52 = n := by
  obtain ⟨m,e,hm,rfl⟩ := ha
  have he : 1022 ≤ e := by
    by_contra! he
    have hu : (m:ℝ) ≤ 2^53 := by exact_mod_cast (le_abs_self m).trans hm
    have hl : (2:ℝ)^e ≤ 2^1021 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hk : (m:ℝ)*2^e*quantum ≤ 2^53*2^1021*quantum := by
      apply mul_le_mul_of_nonneg_right _ (by unfold quantum; positivity)
      exact mul_le_mul hu hl (by positivity) (by positivity)
    exact h.not_ge (hk.trans (by norm_num [quantum]))
  refine ⟨m*2^(e-1022),?_⟩
  have heq : (2:ℝ)^e = 2^(e-1022)*2^1022 := by
    rw [← pow_add,Nat.sub_add_cancel he]
  rw [heq]
  push_cast
  have hh : (2:ℝ)^1022*quantum*2^52 = 1 := by norm_num [quantum]
  calc
    _ = (m:ℝ)*2^(e-1022)*(2^1022*quantum*2^52) := by ring
    _ = _ := by rw [hh,mul_one]

/-- Over 1, a strict half-cell test uniquely determines the rounded result. -/
theorem strict_cell {R : ℝ → ℝ} (h : Rounds quantum R) {a : ℝ} (m : ℤ)
    (lo : 2^52 < m) (hi : m ≤ 2^53)
    (test : |a * 2^52 - m| < 1/2) : R a = (m:ℝ)/2^52 := by
  have hg : Grid quantum ((m:ℝ)/2^52) := by
    refine ⟨m,1022,by rw [abs_le]; omega,?_⟩
    rw [mul_assoc, show (2:ℝ)^1022 * quantum = 1/2^52 by norm_num [quantum]]
    ring
  have hn := mul_le_mul_of_nonneg_right (h.near a _ hg) (by norm_num : (0:ℝ) ≤ 2^52)
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2^52),← abs_mul,← abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2^52),sub_mul,sub_mul,
    div_mul_cancel₀ _ (by norm_num), abs_sub_comm (m:ℝ)] at hn
  have hb : |R a * 2^52 - m| < 1 := by
    have ht := abs_sub_le (R a * 2^52) (a * 2^52) (m:ℝ)
    exact ht.trans_lt ((add_lt_add (hn.trans_lt test) test).trans_eq (by norm_num))
  have hr : 1 < R a := by
    have hm : (2:ℝ)^52 + 1 ≤ m := by exact_mod_cast (show 2^52+1 ≤ m by omega)
    linarith [(abs_lt.mp hb).1]
  obtain ⟨n,hne⟩ := above (h.onGrid a) hr
  rw [hne] at hb
  have hs : |n-m| < 1 := by exact_mod_cast hb
  rw [abs_lt] at hs
  rw [eq_div_iff (by norm_num),hne, show n = m by omega]

end TriOctagon.AxialGrid
