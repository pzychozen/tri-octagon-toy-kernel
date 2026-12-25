module

public import TriOctagon.FlightHorner
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! At most 112 integer units of Horner error, one unit of series tail
and one unit from the final signed division, plus the input radius. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Flight

set_option maxRecDepth 10000
set_option exponentiation.threshold 1500

theorem truncation {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sin x - x*poly x 112 0| * size ≤ 1 := by
  have h := Real.abs_sin_sub_sum_range_le hx (112+1)
  have he := formula x 112 0
  rw [show term x 0 = x by simp [term]] at he
  simp only [zero_add] at he
  rw [he]
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg size)).trans ?_
  have hk : (size:ℝ) ≤ ((2*(112+1)+1).factorial:ℕ) := by
    exact_mod_cast (show size ≤ (2*(112+1)+1).factorial by decide +kernel)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg x) hx)).trans hk

theorem midpoint_value {m : ℤ} {x : ℝ} (hx : |x| ≤ 1) (hm : x*S = m) :
    |Real.sin x * S - ((m*(expansion m : ℤ)/S : ℤ):ℝ)| ≤ 114 := by
  have he : ((m.natAbs^2:ℕ):ℝ) = x^2 * size^2 := by
    rw [← mul_pow,← cast_S,hm]
    norm_cast
    simp
  have ht := truncation hx
  have hh := mul_le_mul hx (accuracy hx he 112 0) (abs_nonneg _) (by norm_num)
  rw [← abs_mul,one_mul] at hh
  let t : ℤ := m * (expansion m : ℤ)
  have hd : (↑(t/S):ℝ) ≤ x*expansion m ∧ x*expansion m ≤ (↑(t/S):ℝ)+1 := by
    have hr : (t:ℝ) = x*expansion m*S := by
      unfold t
      rw [Int.cast_mul,Int.cast_natCast,← hm]
      ring
    have e := rounded (a:=⟨t,t⟩) pos (v:=x*expansion m) hr.le hr.ge
    simpa only [over,Int.cast_add,Int.cast_one] using e
  change |x*((size:ℝ)*poly x 112 0 - expansion m)| ≤ (112:ℕ) at hh
  rw [← cast_S,← abs_of_pos positive,← abs_mul] at ht
  rw [← cast_S,Nat.cast_ofNat] at hh
  rw [abs_le] at ht hh ⊢
  change -114 ≤ Real.sin x*S - ((t/S:ℤ):ℝ) ∧ _
  constructor <;> linarith only [ht.1,ht.2,hh.1,hh.2,hd.1,hd.2]

variable {a : Box} {x : ℝ}

theorem argument (h : In a x) (ha : valid a) : |x| ≤ 1 := by
  have hl : -(S:ℝ) ≤ a.lo := by exact_mod_cast ha.1
  have hh : (a.hi:ℝ) ≤ S := by exact_mod_cast ha.2.1
  rw [abs_le]
  constructor
  · exact (mul_le_mul_iff_left₀ positive).mp (by simpa using hl.trans h.1)
  · exact (mul_le_mul_iff_left₀ positive).mp (by simpa using h.2.trans hh)

theorem sine_correct (h : In a x) (ha : valid a) : In (sine a) (Real.sin x) := by
  let y := (mid a:ℝ)/S
  have e : y*S = mid a := div_mul_cancel₀ _ positive.ne'
  have ho : a.lo ≤ a.hi := by exact_mod_cast h.1.trans h.2
  have hy : In a y := by
    rw [In,e]
    exact_mod_cast (show a.lo ≤ mid a ∧ mid a ≤ a.hi by unfold mid; omega)
  have ht := midpoint_value (argument hy ha) e
  have hl : (2:ℝ)*(mid a:ℝ) ≤ (a.lo:ℝ)+a.hi := by
    exact_mod_cast (show 2*mid a ≤ a.lo+a.hi by unfold mid; omega)
  have hd : |Real.sin x - Real.sin y| * S ≤ (a.hi:ℝ) - mid a := by
    refine (mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le x y) positive.le).trans ?_
    rw [← abs_of_pos positive,← abs_mul,sub_mul,e,abs_le]
    constructor <;> linarith only [h.1,h.2,hl]
  rw [← abs_of_pos positive,← abs_mul,sub_mul,abs_le] at hd
  rw [abs_le] at ht
  simp only [In,sine,Int.cast_sub,Int.cast_add,Int.cast_ofNat]
  constructor <;> linarith only [hd.1,hd.2,ht.1,ht.2]

theorem cosine_correct (h : In a x) (ha : valid a) : In (cosine a) (Real.cos x) := by
  have hb := abs_le.mp (argument h ha)
  have hn := Real.cos_nonneg_of_mem_Icc (x:=x)
    ⟨by linarith [Real.two_le_pi],by linarith [Real.two_le_pi]⟩
  have hs : In (cosSq a) (1 - Real.sin x ^ 2) :=
    (show In (int 1) 1 by simpa using exactInt 1).sub (sine_correct h ha).pow2
  have hr := radical hs ha.2.2
  rwa [← Real.cos_sq',Real.sqrt_sq hn] at hr

end TriOctagon.Flight
