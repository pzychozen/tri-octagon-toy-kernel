module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Tower II signed compression

SRG Geometry §6 and SRG Amplitude Equality §2. The fixed bound 9
and epsilon 10⁻⁹ are distinct from the January signed-grid parameters.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Plateaus
open Filter Topology

def ε : ℝ := 1/10^9
def u := Real.exp (-9)
def v := Real.exp 9
def f := u - ε
def h := v - ε
def cap (r : ℝ) := min v (max u (r+ε))
def C (q : ℝ) := if q = 0 then 0 else if 0 < q then cap q else -cap (-q)

theorem eps_pos : 0 < ε := by norm_num [ε]
theorem u_pos : 0 < u := Real.exp_pos _
theorem u_lt_v : u < v := Real.exp_lt_exp.mpr (by norm_num)

theorem edges : u < 1/512 ∧ 512 < v := by
  have hp : (2:ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp one_ne_zero]
  have hh := pow_lt_pow_left₀ hp (by norm_num) (show (9:ℕ) ≠ 0 by decide)
  rw [← Real.exp_natCast_mul] at hh
  norm_num at hh
  refine ⟨?_,hh⟩
  rw [u, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) hh

theorem f_pos : 0 < f := by
  have h0 : (5:ℝ)/6 ≤ Real.exp (-1/6) := by
    linarith only [Real.add_one_le_exp (-1/6)]
  have hp := pow_le_pow_left₀ (by norm_num) h0 54
  rw [← Real.exp_natCast_mul, show ((54:ℕ):ℝ)*(-1/6) = -9 by norm_num] at hp
  unfold f u ε
  exact sub_pos.mpr (lt_of_lt_of_le (by norm_num) hp)

theorem log_branch (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (min 9 (max (-9) (Real.log (r+ε)))) = cap r := by
  rw [Real.exp_monotone.map_min, Real.exp_monotone.map_max,
    Real.exp_log (add_pos_of_nonneg_of_pos hr eps_pos)]
  rfl

theorem cap_pos (r : ℝ) : 0 < cap r :=
  u_pos.trans_le (le_min u_lt_v.le (le_max_left _ _))

@[simp] theorem zero : C 0 = 0 := by simp [C]

theorem positive {x : ℝ} (hx : 0 < x) : C x = cap x := by simp [C,hx,hx.ne']
theorem negative {x : ℝ} (hx : x < 0) : C x = -cap (-x) := by simp [C,hx.not_gt,hx.ne]

@[simp] theorem odd (x : ℝ) : C (-x) = -C x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [positive (neg_pos.mpr hn), negative hn, neg_neg]
  · simp
  · rw [negative (neg_neg_of_pos hp), positive hp, neg_neg]

theorem floor_iff (x : ℝ) : cap x = u ↔ x ≤ f := by
  rw [cap, f, le_sub_iff_add_le]
  constructor
  · intro h
    exact (max_le_iff.mp ((min_le_iff.mp h.le).resolve_left u_lt_v.not_ge)).2
  · intro h
    rw [max_eq_left h, min_eq_right u_lt_v.le]

theorem ceiling_iff (x : ℝ) : cap x = v ↔ h ≤ x := by
  rw [cap, h, sub_le_iff_le_add]
  constructor
  · intro he
    exact (le_max_iff.mp (le_min_iff.mp he.ge).2).resolve_left u_lt_v.not_ge
  · intro he
    exact min_eq_left (le_max_of_le_right he)

theorem unclipped {x : ℝ} (hf : f < x) (hh : x < h) : C x = x + ε := by
  rw [positive (f_pos.trans hf), cap, max_eq_right (by unfold f at hf; linarith),
    min_eq_right (by unfold h at hh; linarith)]

theorem cap_equal {x y : ℝ} (hne : x ≠ y) :
    cap x = cap y ↔ (x ≤ f ∧ y ≤ f) ∨ (h ≤ x ∧ h ≤ y) := by
  constructor
  · intro he
    by_cases hf : x ≤ f
    · exact Or.inl ⟨hf,(floor_iff y).mp (he.symm.trans ((floor_iff x).mpr hf))⟩
    by_cases hh : h ≤ x
    · exact Or.inr ⟨hh,(ceiling_iff y).mp (he.symm.trans ((ceiling_iff x).mpr hh))⟩
    have hf' : ¬ y ≤ f := fun hy => hf ((floor_iff x).mp (he.trans ((floor_iff y).mpr hy)))
    have hh' : ¬ h ≤ y := fun hy => hh ((ceiling_iff x).mp (he.trans ((ceiling_iff y).mpr hy)))
    have hm (z : ℝ) (hl : ¬ z ≤ f) (hr : ¬ h ≤ z) : cap z = z + ε := by
      rw [← positive (f_pos.trans (lt_of_not_ge hl))]
      exact unclipped (lt_of_not_ge hl) (lt_of_not_ge hr)
    rw [hm x hf hh, hm y hf' hh'] at he
    exact (hne (add_right_cancel he)).elim
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · rw [(floor_iff x).mpr hx, (floor_iff y).mpr hy]
    · rw [(ceiling_iff x).mpr hx, (ceiling_iff y).mpr hy]

def sameSign (x y : ℝ) := (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)

theorem same_plateau {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    C x = C y ↔ sameSign x y ∧
      ((|x| ≤ f ∧ |y| ≤ f) ∨ (h ≤ |x| ∧ h ≤ |y|)) := by
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · simp only [negative hx, negative hy, neg_inj, cap_equal (fun h => hne (neg_inj.mp h)),
      abs_of_neg hx, abs_of_neg hy, sameSign, hx,hy, and_self, or_true, true_and]
  · rw [negative hx, positive hy]
    exact iff_of_false (by linarith only [cap_pos (-x),cap_pos y])
      (by simp [sameSign,hx.not_gt,hy.not_gt])
  · rw [positive hx, negative hy]
    exact iff_of_false (by linarith only [cap_pos x,cap_pos (-y)])
      (by simp [sameSign,hx.not_gt,hy.not_gt])
  · simp only [positive hx, positive hy, cap_equal hne, abs_of_pos hx, abs_of_pos hy,
      sameSign, hx,hy, and_self, true_or, true_and]

theorem interior_difference {x y : ℝ} (hs : sameSign x y)
    (hx : f < |x| ∧ |x| < h) (hy : f < |y| ∧ |y| < h) : C y - C x = y-x := by
  rcases hs with ⟨hp,hq⟩ | ⟨hn,hm⟩
  · rw [abs_of_pos hp] at hx
    rw [abs_of_pos hq] at hy
    rw [unclipped hx.1 hx.2, unclipped hy.1 hy.2]
    ring
  · rw [abs_of_neg hn] at hx
    rw [abs_of_neg hm] at hy
    have ha := unclipped hx.1 hx.2
    have hb := unclipped hy.1 hy.2
    rw [odd] at ha hb
    linarith only [ha,hb]

theorem continuous_nonzero {q : ℝ} (hq : q ≠ 0) : ContinuousAt C q := by
  have hc : Continuous cap :=
    continuous_const.min (continuous_const.max (continuous_id.add continuous_const))
  rcases hq.lt_or_gt with hn | hp
  · apply (hc.comp continuous_id.neg).neg.continuousAt.congr
    filter_upwards [gt_mem_nhds hn] with x hx
    exact (negative hx).symm
  · apply hc.continuousAt.congr
    filter_upwards [lt_mem_nhds hp] with x hx
    exact (positive hx).symm

theorem jump_limit {α : Type} {l : Filter α} {x y : α → ℝ} {X Y : ℝ}
    (hx : Tendsto x l (𝓝 X)) (hy : Tendsto y l (𝓝 Y)) (hX : X ≠ 0) (hY : Y ≠ 0) :
    Tendsto (fun t => C (y t) - C (x t)) l (𝓝 (C Y - C X)) :=
  ((continuous_nonzero hY).tendsto.comp hy).sub ((continuous_nonzero hX).tendsto.comp hx)

end TriOctagon.Plateaus
