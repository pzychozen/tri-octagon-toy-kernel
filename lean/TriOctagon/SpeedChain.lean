module

public import TriOctagon.SpeedProfile

/-! Source-dependent part of the SIM04 speed hierarchy. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

theorem amount_nn (x : Block) : 0 ≤ amount x :=
  div_nonneg (Finset.sum_nonneg fun i _ => norm_nn _) (by positivity)

theorem amount_add (x y : Block) : amount (x+y) ≤ amount x + amount y := by
  have he := mean_mono (m := 8) (fun i => triangle (x i) (y i))
  simpa [amount,mean,Finset.sum_add_distrib,add_div] using he

theorem amount_scale (r : ℝ) (x : Block) : amount (r • x) = |r| * amount x := by
  simp only [amount,mean,Pi.smul_apply,norm_scale,← Finset.mul_sum,mul_div_assoc]

theorem amount_sub (x y : Block) : amount (y-x) = amount (x-y) := by
  unfold amount
  congr 1
  funext i
  exact norm_sub _ _

theorem amount_reverse (x y : Block) : |amount x-amount y| ≤ amount (x-y) := by
  have ha := amount_add (x-y) y
  have hb := amount_add (y-x) x
  rw [sub_add_cancel] at ha
  rw [sub_add_cancel,amount_sub x y] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def gain (x : Block) := 1/(1+amount x)
def kick (a : ℝ) (x g : Block) := a • (gain x • g)
def gamma (a : ℝ) (x y g h : Block) :=
  amount (x-y) + |a| * (|gain x-gain y| * amount g + gain y * amount (g-h))
def coarse (a : ℝ) (x y g h : Block) :=
  (1+|a|) * amount (x-y) + |a| * min (gain x) (gain y) * amount (g-h)

theorem gain_pos (x : Block) : 0 < gain x :=
  one_div_pos.mpr (by linarith [amount_nn x])

theorem gain_diff (x y : Block) : |gain x - gain y| ≤ amount (x-y) := by
  have hx : 0 < 1+amount x := by linarith [amount_nn x]
  have hy : 0 < 1+amount y := by linarith [amount_nn y]
  have he : gain x - gain y = (amount y-amount x) / ((1+amount x)*(1+amount y)) := by
    unfold gain
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm]
  exact (div_le_self (abs_nonneg _) (by
    nlinarith [amount_nn x, amount_nn y,mul_nonneg (amount_nn x) (amount_nn y)])).trans
    (amount_reverse x y)

theorem geometry_bound (x : Vec) (sign : ℝ) (hs : |sign| = 1) :
    norm ((sign/(norm x + 0.01)) • x) < 1 := by
  have hp : 0 < norm x + 0.01 := by linarith [norm_nn x]
  rw [norm_scale,abs_div,hs,abs_of_pos hp,div_mul_eq_mul_div,one_mul,div_lt_iff₀ hp]
  linarith

theorem amount_unit {g : Block} (hg : ∀ i, norm (g i) ≤ 1) : amount g ≤ 1 :=
  (mean_mono hg).trans (by norm_num [mean])

private theorem product_bound (a : ℝ) (x y g h : Block) :
    amount (x-y) + amount (kick a x g-kick a y h) ≤ gamma a x y g h := by
  have he : kick a x g - kick a y h = a • ((gain x-gain y) • g + gain y • (g-h)) := by
    rw [kick,kick,sub_smul,smul_sub,sub_add_sub_cancel,smul_sub]
  rw [gamma,he,amount_scale]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (amount_add _ _).trans
  rw [amount_scale,amount_scale,abs_of_pos (gain_pos y)]

private theorem coarse_side (a : ℝ) (x y g h : Block) (hg : amount g ≤ 1) :
    gamma a x y g h ≤ (1+|a|)*amount (x-y) + |a| * gain y * amount (g-h) := by
  have he := mul_le_mul_of_nonneg_left hg (abs_nonneg (gain x-gain y))
  rw [mul_one] at he
  unfold gamma
  linarith only [mul_le_mul_of_nonneg_left (he.trans (gain_diff x y)) (abs_nonneg a)]

theorem source_chain (a : ℝ) (x y g h : Block)
    (hg : ∀ i, norm (g i) ≤ 1) (hh : ∀ i, norm (h i) ≤ 1) :
    let u := x+kick a x g
    let v := y+kick a y h
    let T := amount (x-y) + amount (kick a x g-kick a y h)
    let Γ := min (gamma a x y g h) (gamma a y x h g)
    amount (u-v) ≤ T ∧ T ≤ Γ ∧ Γ ≤ coarse a x y g h := by
  dsimp only
  refine ⟨?_,le_min (product_bound a x y g h) ?_,?_⟩
  · rw [add_sub_add_comm]
    exact amount_add _ _
  · rw [← amount_sub x y,← amount_sub (kick a x g) (kick a y h)]
    exact product_bound a y x h g
  · unfold coarse
    rcases le_total (gain x) (gain y) with hp|hp
    · rw [min_eq_left hp,← amount_sub x y,← amount_sub g h]
      exact (min_le_right _ _).trans (coarse_side a y x h g (amount_unit hh))
    · rw [min_eq_right hp]
      exact (min_le_left _ _).trans (coarse_side a x y g h (amount_unit hg))

end TriOctagon.Speed
