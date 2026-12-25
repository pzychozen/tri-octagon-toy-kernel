module

public import TriOctagon.Digits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Overlapping pairs of positive weights

The step takes (a,b) to (b,c). The index in the final telescoping sum
measures depth in a positive profile.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.PairShift

def R (a b : ℝ) := (a+b)/2
def X (a b : ℝ) := (a-b)/2
def height (a b : ℝ) := Real.sqrt (a*b)
def rho (a b : ℝ) := Real.log (a/b)/2
def scale (a c : ℝ) := Real.sqrt (c/a)
def eta (a b c : ℝ) := Real.log (b^2/(a*c))/2
def diag (a b c : ℝ) := (b/a + c/b)/2
def off (a b c : ℝ) := (b/a - c/b)/2

variable {a b c : ℝ}

theorem scale_ratio (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height b c / height a b = scale a c := by
  rw [height,height,← Real.sqrt_div (by positivity),scale]
  congr 1
  field_simp

theorem height_ratio_sq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    height b c ^2 / height a b ^2 = c/a := by
  rw [← div_pow,scale_ratio ha hb hc,scale,Real.sq_sqrt (by positivity)]

theorem eta_diff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    rho b c - rho a b = eta a b c := by
  rw [rho,rho,← sub_div, ← Real.log_div (by positivity) (by positivity),eta]
  congr 2
  field_simp

private theorem exp_eta (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Real.exp (eta a b c) ^2 = b^2/(a*c) := by
  rw [sq, ← Real.exp_add,eta,add_halves,Real.exp_log (by positivity)]

theorem multipliers (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scale a c * Real.exp (eta a b c) = b/a ∧ scale a c * Real.exp (-eta a b c) = c/b := by
  have hs : scale a c ^2 = c/a := Real.sq_sqrt (by positivity)
  have hp : 0 < scale a c := by unfold scale; positivity
  constructor
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,hs,exp_eta ha hb hc]
    field_simp
  · apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.exp_neg,mul_pow,hs,inv_pow,exp_eta ha hb hc]
    field_simp

theorem scaled_boost (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scale a c * Real.cosh (eta a b c) = diag a b c ∧
    scale a c * Real.sinh (eta a b c) = off a b c := by
  obtain ⟨h,h'⟩ := multipliers ha hb hc
  rw [Real.cosh_eq,Real.sinh_eq,← mul_div_assoc,← mul_div_assoc,mul_add,mul_sub,h,h']
  exact ⟨rfl,rfl⟩

theorem step (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    diag a b c * R a b + off a b c * X a b = R b c ∧
    off a b c * R a b + diag a b c * X a b = X b c := by
  unfold diag off R X
  constructor <;> field_simp <;> ring

theorem determinant (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    diag a b c ^ 2 - off a b c ^ 2 = c/a := by
  unfold diag off
  field_simp
  ring

theorem bilinear (ha : 0 < a) (hb : 0 < b) (c x y u v : ℝ) :
    (diag a b c*x + off a b c*y)*(diag a b c*u + off a b c*v) -
    (off a b c*x + diag a b c*y)*(off a b c*u + diag a b c*v) =
    (c/a)*(x*u-y*v) := by
  rw [← determinant ha hb c]
  ring

theorem fixed_iff (ha : 0 < a) (hc : 0 < c) : scale a c = 1 ↔ c = a := by
  constructor
  · intro hs
    have h : scale a c ^2 = c/a := Real.sq_sqrt (by positivity)
    rwa [hs, one_pow, eq_comm, div_eq_one_iff_eq ha.ne'] at h
  · rintro rfl
    rw [scale,div_self ha.ne',Real.sqrt_one]

theorem scaling_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    eta a b c = 0 ↔ b^2 = a*c := by
  constructor
  · intro he
    have h := exp_eta ha hb hc
    rwa [he, Real.exp_zero, one_pow, eq_comm, div_eq_one_iff_eq (by positivity)] at h
  · intro h
    rw [eta,h,div_self (by positivity), Real.log_one,zero_div]

theorem telescoping (w : ℕ → ℝ) (r n : ℕ) (hw : ∀ i ≤ n, 0 < w (r+i)) :
    ∑ i ∈ Finset.range n, rho (w (r+i)) (w (r+i+1)) = rho (w r) (w (r+n)) := by
  have h0 : 0 < w r := hw 0 (by omega)
  induction n with
  | zero => simp [rho,div_self h0.ne']
  | succ n ih =>
    have hn := hw n (by omega)
    have hs := hw (n+1) le_rfl
    rw [Finset.sum_range_succ,ih (fun i hi => hw i (by omega)),Nat.add_assoc]
    unfold rho
    rw [Real.log_div h0.ne' hn.ne',Real.log_div hn.ne' hs.ne',Real.log_div h0.ne' hs.ne']
    ring

open TriOctagon.Digits in
theorem first_shift :
    weight 4 / weight 2 = 71/200 ∧
    eta (weight 2) (weight 3) (weight 4) = Real.log (16129/5112)/2 ∧
    diag (weight 2) (weight 3) (weight 4) = 21241/30480 ∧
    off (weight 2) (weight 3) (weight 4) = 11017/30480 := by
  norm_num [certified_weights.1,certified_weights.2.1,certified_weights.2.2.1,eta,diag,off]

end TriOctagon.PairShift
