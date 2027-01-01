import Bridge

/-! Falsification control. After the first actual Paper G update there is
no matching factor rectangle at any step, even if closeness is dropped. -/
noncomputable section
namespace TriOctagon.OneTick
open Native Readouts Magnetic Alternating Native309 Compare309 SRGFourMarks

def gainG (i : ZMod 3) : ℝ :=
  if i = 0 then 2/5 else if i = 1 then 82208964704604097/200000000000000000
  else 1335310346037241/2000000000000000

def nextG : Triad := fun i => (gainG i : ℂ) * input i

theorem aligned (u : Wells 3) (m μ : ℝ) :
    pre (paper u m μ).ε (paper u m μ).g (paper u m μ).k input = nextG := by
  funext i
  simp only [pre, input_unit, Graph.lap_total, input_sum, nextG, paper, gainG]
  split_ifs <;> push_cast <;> ring

theorem first_step (u : Wells 3) (m μ : ℝ) :
    F (paper u m μ) input = nextG := by
  have h (i : ZMod 3) : (3:ℕ) • ((nextG i).arg : Real.Angle) = 0 := by
    have hp : 0 < gainG i := by unfold gainG; split_ifs <;> norm_num
    rw [nextG, Complex.arg_ofReal_mul hp, ← Complex.arg_pow_coe_angle, input_cube]
    simp
  have hp (i j : ZMod 3) : pair (nextG i) (nextG j) = 0 := by
    rw [Symmetry.pair_angle, smul_sub, h, h, sub_self]
    simp
  rw [F, step, aligned]
  funext i
  simp [sync, kick, hp]

private theorem hz : (2 : ZMod 3) ≠ 0 := by decide
private theorem ho : (2 : ZMod 3) ≠ 1 := by decide

theorem next_intensity : intensity nextG = (gainG 0)^2 + (gainG 1)^2 + (gainG 2)^2 := by
  simp [intensity, nextG, Complex.normSq_eq_norm_sq, input_unit]

theorem positive : 0 < intensity nextG := by
  rw [next_intensity]
  norm_num [gainG, hz, ho]

theorem next_area : chiralSq nextG =
    3/4 * ((gainG 0 * gainG 1)^2 + (gainG 1 * gainG 2)^2 + (gainG 2 * gainG 0)^2) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  norm_num [chiralSq, nextG, cA, cB, cC, area, input, hz, ho, Complex.mul_re, Complex.mul_im]
  ring_nf
  rw [hs]
  ring

theorem next_bounds :
    72339487/10^9 < areaMean nextG ∧ areaMean nextG < 72339489/10^9 := by
  rw [areaMean, next_area, next_intensity]
  norm_num [gainG, hz, ho]

theorem ratio_gap :
    69118/10^6 * areaMean nextG < 1/200 ∧ 1/200 < 69119/10^6 * areaMean nextG := by
  constructor <;> linarith only [next_bounds.1, next_bounds.2]

set_option maxHeartbeats 2000000 in
theorem impossible {k u v : ℕ} (hf : u*v=k+1)
    (lo : 69118 * (k+u+v) < 10^6 * (v-u))
    (hi : 10^6 * (v-u) < 69119 * (k+u+v)) : False := by
  have hu : u ≤ 13 := by
    by_contra! big
    have m := Nat.mul_le_mul_right v (show 14 ≤ u by omega)
    omega
  interval_cases u <;> omega

theorem no_second_match {k u v : ℕ} (hk : 1 < k) (hf : u*v=k+1) (lt : u < v)
    (a : Wells 3) (m μ h : ℝ) (hh : h ≠ 0) :
    let p := paper a m μ
    ¬ Fits k u v p.ε p.g p.l p.k (F p input) h := by
  dsimp only
  rw [first_step, Fits, paper_response _ _ _ _ _ positive hh]
  intro e
  have ho' := outer_pos hk u v
  have ha : 0 < areaMean nextG := by linarith only [next_bounds.1]
  have hl : 69118 * outer k u v < 10^6 * inner k u v := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [e, mul_lt_mul_of_pos_right ratio_gap.1 ho']
  have hr : 10^6 * inner k u v < 69119 * outer k u v := by
    apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [e, mul_lt_mul_of_pos_right ratio_gap.2 ho']
  unfold Compare309.inner at hl hr
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht : (↑(v-u : ℕ) : ℝ) = (v:ℝ)-u := Nat.cast_sub lt.le
  apply impossible hf
  · have w : 69118 * ((k:ℝ)+u+v) < 10^6 * (↑(v-u : ℕ) : ℝ) := by
      rw [ht]
      apply lt_of_mul_lt_mul_left _ kp.le
      linarith only [hl, inner_formula k u v, outer_formula k u v]
    exact_mod_cast w
  · have w : 10^6 * (↑(v-u : ℕ) : ℝ) < 69119 * ((k:ℝ)+u+v) := by
      rw [ht]
      apply lt_of_mul_lt_mul_left _ kp.le
      linarith only [hr, inner_formula k u v, outer_formula k u v]
    exact_mod_cast w

end TriOctagon.OneTick
