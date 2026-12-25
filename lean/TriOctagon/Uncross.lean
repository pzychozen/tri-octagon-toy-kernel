module

public import TriOctagon.Damping
public import Mathlib.Tactic.FinCases

/-! A finite-difference uncrossing argument for the SIM04 weighted cost. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

def cost (a b : ℝ) := (slope (min a b))^2 * (a-b)^2

theorem cost_flip (a b : ℝ) : cost a b = cost b a := by
  rw [cost,cost,min_comm]; ring

private theorem ordered {a b c e : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (g : c ≤ e) (hh : a ≤ c) :
    cost a c + cost b e ≤ cost a e + cost b c := by
  have hp : a ≤ min b c := le_min h hh
  have hq : min b c ≤ min b e := min_le_min le_rfl g
  have he := pow_le_pow_left₀ (slope_pos ((ha.trans hp).trans hq)).le
    (slope_anti (ha.trans hp) hq) 2
  have hf := pow_le_pow_left₀ (slope_pos (ha.trans hp)).le (slope_anti ha hp) 2
  have hu : (b-e)^2-(b-c)^2 ≤ (a-e)^2-(a-c)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]
  have hv : 0 ≤ (a-e)^2-(a-c)^2 := by
    nlinarith [pow_le_pow_left₀ (sub_nonneg.mpr hh) (show c-a ≤ e-a by linarith) 2]
  simp only [cost,min_eq_left hh,min_eq_left (hh.trans g)]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (b-e)),
    mul_le_mul_of_nonneg_left hu (sq_nonneg (slope (min b c))), mul_le_mul_of_nonneg_right hf hv]

theorem uncross {a b c e : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a ≤ b) (g : c ≤ e) :
    cost a c + cost b e ≤ cost a e + cost b c := by
  rcases le_total a c with hh|hh
  · exact ordered ha h g hh
  · rw [cost_flip a c,cost_flip b e,cost_flip a e,cost_flip b c,add_comm (cost e a)]
    exact ordered hc g h hh

theorem compare_cost {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e) :
    cost (min a b) (min c e) + cost (max a b) (max c e) ≤ cost a c + cost b e := by
  rcases le_total a b with hab|hab <;> rcases le_total c e with hce|hce
  · simp [min_eq_left hab,max_eq_right hab,min_eq_left hce,max_eq_right hce]
  · rw [min_eq_left hab,max_eq_right hab,min_eq_right hce,max_eq_left hce]
    exact uncross ha he hab hce
  · rw [min_eq_right hab,max_eq_left hab,min_eq_left hce,max_eq_right hce,add_comm (cost a c)]
    exact uncross hb hc hab hce
  · rw [min_eq_right hab,max_eq_left hab,min_eq_right hce,max_eq_left hce,add_comm (cost a c)]

def left (x : Vec) : Vec := ![min (x 0) (x 1),max (x 0) (x 1),x 2]
def right (x : Vec) : Vec := ![x 0,min (x 1) (x 2),max (x 1) (x 2)]
def sorted (x : Vec) := left (right (left x))
def profile (x : Vec) := sorted (fun i => |x i|)
def nn (x : Vec) := ∀ i, 0 ≤ x i
def paired (x y : Vec) := ∑ i, cost (x i) (y i)

theorem sorted_order (x : Vec) : sorted x 0 ≤ sorted x 1 ∧ sorted x 1 ≤ sorted x 2 := by
  simp only [sorted,left,right,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact ⟨min_le_max, max_le (le_trans min_le_max (le_max_left _ _))
    (le_trans (min_le_left _ _) (le_max_left _ _))⟩

theorem extrema {x : Vec} (hx : nn x) : nn (left x) ∧ nn (right x) := by
  unfold nn at hx
  constructor <;> intro i <;> fin_cases i <;> simp [left,right,hx]

theorem profile_nn (x : Vec) : nn (profile x) :=
  (extrema (extrema (extrema (show nn (fun i => |x i|) from fun _ => abs_nonneg _)).1).2).1

theorem sorted_sum (F : ℝ → ℝ) (x : Vec) : ∑ i, F (sorted x i) = ∑ i, F (x i) := by
  have hp (a b : ℝ) : F (min a b)+F (max a b) = F a + F b := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,add_comm]
  have hl (v : Vec) : ∑ i, F (left v i) = ∑ i, F (v i) := by
    simp [left,Fin.sum_univ_succ,← add_assoc,hp]
  have hr (v : Vec) : ∑ i, F (right v i) = ∑ i, F (v i) := by
    simp [right,Fin.sum_univ_succ,hp]
  rw [sorted,hl,hr,hl]

private theorem cost_left {x y : Vec} (hx : nn x) (hy : nn y) :
    paired (left x) (left y) ≤ paired x y := by
  simp [paired,left,Fin.sum_univ_succ,← add_assoc]
  exact compare_cost (hx 0) (hx 1) (hy 0) (hy 1)

private theorem cost_right {x y : Vec} (hx : nn x) (hy : nn y) :
    paired (right x) (right y) ≤ paired x y := by
  simp [paired,right,Fin.sum_univ_succ]
  exact compare_cost (hx 1) (hx 2) (hy 1) (hy 2)

theorem sorted_cost {x y : Vec} (hx : nn x) (hy : nn y) :
    paired (sorted x) (sorted y) ≤ paired x y := by
  exact (cost_left (extrema (extrema hx).1).2 (extrema (extrema hy).1).2).trans
    ((cost_right (extrema hx).1 (extrema hy).1).trans (cost_left hx hy))

end TriOctagon.Speed
