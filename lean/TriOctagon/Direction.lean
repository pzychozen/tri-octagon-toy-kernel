module

public import TriOctagon.Switch
public import TriOctagon.FourierBox

/-! # The second native step after the GM03 Fourier preparation -/

@[expose] public section
noncomputable section
namespace TriOctagon.Direction
open Native Readouts FourierBox Magnetic GravityBox

def radial (s : ℝ) (i : ZMod 3) := 1 + s*(gain i - 1)

theorem factor (s : ℝ) (i : ZMod 3) : path s i = (radial s i : ℂ)*input i := by
  simp only [path, endpoint, radial, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Complex.real_smul]
  push_cast
  ring

theorem radii {s : ℝ} (hs : s ∈ box) (i : ZMod 3) :
    9/10 < radial s i ∧ radial s i < 1 := by
  obtain ⟨hl, hu⟩ := hs
  unfold radial gain
  split_ifs <;> constructor <;> linarith

theorem radius {s : ℝ} (hs : s ∈ box) (i : ZMod 3) : ‖path s i‖ = radial s i := by
  rw [factor,norm_mul, input_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [(radii hs i).1] : 0 < radial s i)]

theorem recover_middle {s : ℝ} (hs : s ∈ box) :
    37/40 ≤ ‖path s 1‖ ∧ 20*(1-‖path s 1‖) = s := by
  rw [radius hs]
  norm_num [radial, gain]
  constructor <;> linarith [hs.2]

theorem path_sum (s : ℝ) :
    Graph.total (path s) = ((s:ℂ)/10000)*(input 2-input 0) := by
  have hz : (2 : ZMod 3) ≠ 0 := by decide
  have ho : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [Graph.total, factor, radial, gain, hz, ho]
  have h := input_sum
  unfold Graph.total at h
  linear_combination (1-(s:ℂ)/20)*h

theorem coupling_small {s : ℝ} (hs : s ∈ box) : ‖Graph.total (path s)/60‖ < 1/200000 := by
  have h : ‖input 2-input 0‖^2 = 3 := by
    have hz : (2 : ZMod 3) ≠ 0 := by decide
    have ho : (2 : ZMod 3) ≠ 1 := by decide
    rw [← Complex.normSq_eq_norm_sq]
    norm_num [input,hz,ho,Complex.normSq_apply]
    linear_combination (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))/4
  have hp : 0 < s := by linarith [hs.1]
  have hn : ‖input 2-input 0‖ < 2 := by nlinarith
  rw [path_sum, norm_div, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  norm_num
  nlinarith [mul_lt_mul_of_pos_left hn hp, hs.2]

def coeff (s : ℝ) (i : ZMod 3) := 19/20 + (npcWells i - ‖path s i‖^2)/10

theorem coeff_bounds {s : ℝ} (hs : s ∈ box) (i : ZMod 3) :
    9499/10000 ≤ coeff s i ∧ coeff s i ≤ 9691/10000 := by
  obtain ⟨hl,hu⟩ := radii hs i
  rw [coeff, radius hs]
  unfold npcWells
  split_ifs <;> constructor <;> nlinarith

def v (s : ℝ) := pre (1/10) (1/60) npcWells (path s)
def control (s l : ℝ) := step (1/10) (1/60) l npcWells (path s)

theorem second_pre (s : ℝ) (i : ZMod 3) :
    v s i = (coeff s i : ℂ) * path s i + Graph.total (path s) / 60 := by
  rw [v, pre, Graph.lap_total, coeff]
  push_cast
  ring

theorem regular {s : ℝ} (hs : s ∈ box) (i : ZMod 3) :
    170981/200000 < ‖v s i‖ ∧ 5561/200000 < ‖path s i‖ - ‖v s i‖ := by
  obtain ⟨hl, hu⟩ := coeff_bounds hs i
  have hp : 0 < coeff s i := by linarith
  have hr : 9/10 < ‖path s i‖ := by rw [radius hs]; exact (radii hs i).1
  have hm : ‖(coeff s i : ℂ)*path s i‖ = coeff s i * ‖path s i‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have ht := norm_add_le ((coeff s i : ℂ)*path s i) (Graph.total (path s)/60)
  have hb := norm_sub_le (v s i) (Graph.total (path s)/60)
  rw [second_pre, add_sub_cancel_right, hm, ← second_pre] at hb
  rw [← second_pre,hm] at ht
  have hc := coupling_small hs
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (path s i))]
  · nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (path s i))]

theorem component {s : ℝ} (hs : s ∈ box) (l : ℝ) (i : ZMod 3) :
    5561/200000 < ‖control s l i - path s i‖ := by
  have he : ‖control s l i‖ = ‖v s i‖ := norm_step _ _ _ _ _ _
  have h := norm_sub_le (control s l i) (control s l i - path s i)
  rw [sub_sub_cancel, he] at h
  linarith [(regular hs i).2]

theorem direction_length {s : ℝ} (hs : s ∈ box) (l : ℝ) :
    Real.sqrt 3*(5561/200000) <
      Real.sqrt (∑ i : ZMod 3, ‖control s l i - path s i‖^2) := by
  have h : ∀ i, (5561/200000 : ℝ)^2 < ‖control s l i - path s i‖^2 :=
    fun i => by nlinarith [component hs l i]
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i (_ : i ∈ Finset.univ) => h i)
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  apply Real.lt_sqrt_of_sq_lt
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact hsum

theorem middle_test {s : ℝ} (hs : s ∈ box) (l : ℝ) {exposed : Triad}
    (hm : Switch.Matches (path s) exposed (control s l) s) :
    control s l 1 - path s 1 ≠ 0 ∧
    exposed 1 - path s 1 = (2*(20*(1-‖path s 1‖))-1) • (control s l 1 - path s 1) := by
  rw [(recover_middle hs).2]
  exact ⟨norm_pos_iff.mp (by linarith [component hs l 1]), congrFun hm 1⟩

end TriOctagon.Direction
