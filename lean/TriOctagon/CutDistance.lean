module

public import TriOctagon.Regional
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-! Exact cut distances to both closed supports on the periodic carrier. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Route

structure Supports where
  L : ℝ
  η : ℝ
  ε : ℝ
  width : 0 < ε
  split : ε < η
  separated : 2*η < L/2

/-- Universal cover of both closed tents, translated by every integer period. -/
def present (S : Supports) (y : ℝ) :=
  ∃ k : ℤ, abs (abs (y-k*S.L)-S.η) ≤ S.ε

def gap (S : Supports) (A : ℝ) := max (|A-S.η|-S.ε) 0

theorem criterion (S : Supports) (A : ℝ) :
    (A < S.η-S.ε → gap S A = S.η-S.ε-A) ∧
    (S.η-S.ε ≤ A → A ≤ S.η+S.ε → gap S A = 0) ∧
    (S.η+S.ε < A → gap S A = A-S.η-S.ε) := by
  unfold gap
  refine ⟨fun h => ?_,fun h₁ h₂ => ?_,fun h => ?_⟩
  · rw [abs_of_neg (by linarith [S.width]),max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨by linarith,by linarith⟩))]
  · rw [abs_of_pos (by linarith [S.width]),max_eq_left (by linarith)]

theorem nearest (S : Supports) : gap S 0 = S.η-S.ε ∧ 0 < gap S 0 := by
  have hp := sub_pos.mpr S.split
  rw [(criterion S 0).1 hp,sub_zero]
  exact ⟨rfl,hp⟩

private theorem period_does_not_help (S : Supports) {x y : ℝ}
    (hx : |x| ≤ S.L/2) (k : ℤ) (hy : |y-k*S.L| ≤ S.L/2) :
    abs (|x|-|y-k*S.L|) ≤ |x-y| := by
  have hp : 0 < S.L := by linarith [S.width,S.split,S.separated]
  by_cases hk : k = 0
  · subst k
    simpa using abs_abs_sub_abs_le x y
  have hu : 1 ≤ |(k:ℝ)| := by
    rcases lt_or_gt_of_ne hk with hn|hn
    · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      exact le_trans (by linarith : (1:ℝ) ≤ -k) (neg_le_abs _)
    · have h : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      exact h.trans (le_abs_self _)
  have hv : S.L ≤ |(k:ℝ)*S.L| := by
    rw [abs_mul,abs_of_pos hp]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hp.le
  have ht : S.L ≤ |x| + |x-y| + |y-k*S.L| := by
    refine hv.trans ?_
    calc
      _ = |x + -(x-y) + -(y-k*S.L)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by
        simp only [abs_neg]
        exact add_le_add_left (by simpa only [abs_neg] using abs_add_le x (-(x-y))) _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem lower (S : Supports) {x y : ℝ} (hx : |x| ≤ S.L/2)
    (hy : present S y) : gap S |x| ≤ |x-y| := by
  obtain ⟨k,hk⟩ := hy
  have h : |y-k*S.L| ≤ S.L/2 := by linarith [(abs_le.mp hk).2,S.split,S.separated]
  have he := period_does_not_help S hx k h
  apply max_le _ (abs_nonneg _)
  apply sub_le_iff_le_add.mpr
  rw [show |x|-S.η = (|x|-|y-k*S.L|)+(|y-k*S.L|-S.η) by ring]
  exact (abs_add_le _ _).trans (add_le_add he hk)

private theorem pos_nearest (S : Supports) {x : ℝ} (hx : 0 ≤ x) :
    ∃ y, abs (|y|-S.η) ≤ S.ε ∧ |x-y| = gap S x := by
  have hw := S.width
  have hs := S.split
  by_cases hi : x < S.η-S.ε
  · refine ⟨S.η-S.ε,?_,?_⟩
    · rw [abs_of_pos (sub_pos.mpr hs)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_neg (sub_neg.mpr hi),(criterion S x).1 hi]
      ring
  by_cases ho : S.η+S.ε < x
  · refine ⟨S.η+S.ε,?_,?_⟩
    · rw [abs_of_pos (show 0 < S.η + S.ε by linarith)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [abs_of_pos (sub_pos.mpr ho),(criterion S x).2.2 ho]
      ring
  refine ⟨x,?_,?_⟩
  · rw [abs_of_nonneg hx]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [sub_self,abs_zero,(criterion S x).2.1 (le_of_not_gt hi) (le_of_not_gt ho)]

/-- Exact minimum over all images, at either cut, including support endpoints. -/
theorem cut_distance (S : Supports) {x : ℝ} (hx : |x| ≤ S.L/2) :
    IsLeast {d | ∃ y, present S y ∧ |x-y| = d} (gap S |x|) := by
  constructor
  · obtain ⟨y,hy,h⟩ := pos_nearest S (abs_nonneg x)
    rcases le_total 0 x with h'|h'
    · exact ⟨y,⟨0,by simpa using hy⟩,by simpa [abs_of_nonneg h'] using h⟩
    · refine ⟨-y,⟨0,by simpa using hy⟩,?_⟩
      rw [← h,abs_of_nonpos h',show x - -y = -(-x-y) by ring,abs_neg]
  · rintro _ ⟨y,hy,rfl⟩
    exact lower S hx hy

def Supported (S : Supports) (F : ℝ → ℝ → ℝ) :=
  ∀ t s, F t s ≠ 0 → present S s

/-- Empty preparation with full time-dependent forcing, in a chosen signed direction. -/
def characteristic (F : ℝ → ℝ → ℝ) (v x t : ℝ) :=
  (∫ r in (0:ℝ)..t, F r (x-v*(t-r))) / Real.sqrt 2

def power (F : ℝ → ℝ → ℝ) (c x t : ℝ) :=
  c/2 * (characteristic F c x t ^ 2 - characteristic F (-c) x t ^ 2)

theorem silent {S : Supports} {F : ℝ → ℝ → ℝ} (hF : Supported S F)
    {x v t : ℝ} (hx : |x| ≤ S.L/2) (ht : 0 ≤ t) (hg : |v| * t < gap S |x|) :
    characteristic F v x t = 0 := by
  unfold characteristic
  have h : Set.EqOn (fun r => F r (x-v*(t-r))) (fun _ => (0:ℝ)) (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht]
    intro r hr
    change F r (x-v*(t-r)) = 0
    by_contra hc
    have hd := lower S hx (hF r _ hc)
    rw [sub_sub_cancel,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2)] at hd
    exact hg.not_ge (hd.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hr.1) (abs_nonneg _)))
  rw [intervalIntegral.integral_congr h]
  simp

theorem silent_pair {S : Supports} {F : ℝ → ℝ → ℝ} (hF : Supported S F)
    {x c t : ℝ} (hx : |x| ≤ S.L/2) (hc : 0 < c) (ht : 0 ≤ t) (hg : t < gap S |x| / c) :
    characteristic F c x t = 0 ∧ characteristic F (-c) x t = 0 ∧ power F c x t = 0 := by
  have h : c*t < gap S |x| := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hg
  have hp := silent hF (v := c) hx ht (by rwa [abs_of_pos hc])
  have hn := silent hF (v := -c) hx ht (by rwa [abs_neg,abs_of_pos hc])
  exact ⟨hp,hn,by simp [power,hp,hn]⟩

end TriOctagon.Route
