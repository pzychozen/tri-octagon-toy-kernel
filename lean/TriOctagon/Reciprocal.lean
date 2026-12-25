module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Reciprocal shells

This is the positive diagonal A = B = λ of the plus-sign rational map
displayed in TriOcta Lab, Science Atlas, Reciprocal shells.
The hinge is treated before cancellation. The scalar map is a separate
observer. Its parameter has no implicit connection to native synchronization.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.Readouts.Reciprocal

def num (l x : ℝ) : ℝ := l * x^4 + l * x^2 + 1
def den (l x : ℝ) : ℝ := x^4 + l * x^2 + l
def f (l x : ℝ) : ℝ := num l x / den l x
def fold (x : ℝ) : ℝ := x + 1/x
def larger (s : ℝ) : ℝ := (s + Real.sqrt ((s-2)*(s+2))) / 2
def fixedFold (l : ℝ) : ℝ := (l - 1 + Real.sqrt ((l-1)^2 + 4)) / 2

variable {l x : ℝ}

theorem den_pos (hl : 0 < l) (x : ℝ) : 0 < den l x := by
  unfold den
  positivity

theorem f_pos (hl : 0 < l) (x : ℝ) : 0 < f l x := by
  unfold f num den
  positivity

theorem hinge (hl : 0 < l) : f l 1 = 1 := by
  rw [f, div_eq_iff (den_pos hl 1).ne']
  unfold num den
  ring

theorem fold_inv (x : ℝ) : fold (1/x) = fold x := by
  unfold fold
  rw [one_div_one_div, add_comm]

theorem reciprocal (hl : 0 < l) (hx : 0 < x) : f l (1/x) = 1 / f l x := by
  change num l (1/x) / den l (1/x) = 1 / f l x
  rw [div_eq_div_iff (den_pos hl (1/x)).ne' (f_pos hl x).ne']
  unfold f num den
  have hd := (den_pos hl x).ne'
  unfold den at hd
  field_simp
  ring

/-- Independent exact iterations from reciprocal starts remain reciprocal. -/
theorem product_iterates (hl : 0 < l) (hx : 0 < x) (n : ℕ) :
    (f l)^[n] x * (f l)^[n] (1/x) = 1 := by
  have hp (m : ℕ) : 0 < (f l)^[m] x := by
    induction m with
    | zero => exact hx
    | succ m _ => rw [Function.iterate_succ_apply']; exact f_pos hl _
  induction n with
  | zero => simp [hx.ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hi : (f l)^[n] (1/x) = 1 / (f l)^[n] x := by
      rw [eq_div_iff (hp n).ne', mul_comm]
      exact ih
    rw [hi, reciprocal hl (hp n)]
    field_simp [(f_pos hl ((f l)^[n] x)).ne']

theorem fold_gt (hx : 0 < x) (h1 : x ≠ 1) : 2 < fold x := by
  have h : x * (fold x - 2) = (x - 1)^2 := by
    unfold fold
    field_simp
    ring
  by_contra! hle
  have h0 := mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.mpr hle)
  rw [h] at h0
  exact (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)).not_ge h0

theorem larger_spec {s : ℝ} (hs : 2 < s) :
    1 < larger s ∧ fold (larger s) = s := by
  have hp : 0 ≤ (s-2)*(s+2) := mul_nonneg (by linarith) (by linarith)
  have ht : 1 < larger s := by
    unfold larger
    linarith only [hs, Real.sqrt_nonneg ((s-2)*(s+2))]
  refine ⟨ht, ?_⟩
  have h0 : larger s ≠ 0 := by linarith
  unfold fold
  field_simp
  unfold larger
  linarith only [Real.sq_sqrt hp]

/-- A folded coordinate determines a positive point up to inversion. -/
theorem fold_eq_iff {y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    fold x = fold y ↔ x = y ∨ x = 1/y := by
  constructor
  · intro h
    unfold fold at h
    field_simp at h
    have hz : (x-y)*(x*y-1) = 0 := by linarith only [h]
    rwa [mul_eq_zero, sub_eq_zero, sub_eq_zero, ← eq_div_iff hy.ne'] at hz
  · rintro (rfl | rfl)
    · rfl
    · exact fold_inv _

theorem fixed_iff (hl : 0 < l) (hx : 0 < x) (h1 : x ≠ 1) :
    f l x = x ↔ fold x ^ 2 + (1-l) * fold x - 1 = 0 := by
  have h : num l x - x * den l x =
      (1-x) * x^2 * (fold x ^ 2 + (1-l) * fold x - 1) := by
    unfold num den fold
    field_simp
    ring
  rw [f, div_eq_iff (den_pos hl x).ne', ← sub_eq_zero, h,
    mul_eq_zero, or_iff_right (mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) (pow_ne_zero _ hx.ne'))]

theorem swap_iff (hl : 0 < l) (hx : 0 < x) (h1 : x ≠ 1) :
    f l x = 1/x ↔ l * fold x = 1 := by
  have h : num l x * x - 1 * den l x =
      (x-1) * x^2 * (fold x + 1) * (l * fold x - 1) := by
    unfold num den fold
    field_simp
    ring
  have hp : 0 < fold x + 1 := by linarith only [fold_gt hx h1]
  have hne := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (pow_ne_zero 2 hx.ne')) hp.ne'
  rw [f, div_eq_div_iff (den_pos hl x).ne' hx.ne', ← sub_eq_zero, h, mul_eq_zero,
    or_iff_right hne, sub_eq_zero]

theorem fixedFold_spec (hl : 5/2 < l) :
    2 < fixedFold l ∧ fixedFold l ^ 2 + (1-l) * fixedFold l - 1 = 0 := by
  have h : fixedFold l ^ 2 + (1-l) * fixedFold l - 1 = 0 := by
    unfold fixedFold
    linarith only [Real.sq_sqrt (show 0 ≤ (l-1)^2 + 4 by positivity)]
  have hp : 0 < fixedFold l := by
    unfold fixedFold
    linarith only [hl, Real.sqrt_nonneg ((l-1)^2 + 4)]
  refine ⟨?_, h⟩
  by_contra! hh
  have hlt := mul_pos (sub_pos.mpr hl) hp
  have hge := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ fixedFold l + 1/2 by linarith)
  linarith only [h, hlt, hge]

theorem fixed_exists (hl : 0 < l) :
    (∃ x, 0 < x ∧ x ≠ 1 ∧ f l x = x) ↔ 5/2 < l := by
  constructor
  · rintro ⟨x, hx, h1, h⟩
    have he := (fixed_iff hl hx h1).mp h
    have hs := fold_gt hx h1
    by_contra! hle
    have h0 := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ fold x by linarith)
    have hp := mul_pos (sub_pos.mpr hs) (show 0 < fold x + 1/2 by linarith)
    linarith only [he, h0, hp]
  · intro ht
    obtain ⟨hs, he⟩ := fixedFold_spec ht
    obtain ⟨h1, hf⟩ := larger_spec hs
    have hx := lt_trans zero_lt_one h1
    refine ⟨_, hx, h1.ne', (fixed_iff hl hx h1.ne').mpr ?_⟩
    rwa [hf]

theorem swap_exists (hl : 0 < l) :
    (∃ x, 0 < x ∧ x ≠ 1 ∧ f l x = 1/x) ↔ l < 1/2 := by
  constructor
  · rintro ⟨x, hx, h1, h⟩
    have he := (swap_iff hl hx h1).mp h
    linarith only [he, mul_lt_mul_of_pos_left (fold_gt hx h1) hl]
  · intro ht
    have hs : 2 < 1/l := by rw [lt_div_iff₀ hl]; linarith
    obtain ⟨h1, hf⟩ := larger_spec hs
    have hx := lt_trans zero_lt_one h1
    refine ⟨_, hx, h1.ne', (swap_iff hl hx h1.ne').mpr ?_⟩
    rw [hf]
    field_simp

/-! ## Exhausting positive orbits of period dividing two -/

private theorem cycle_swap {y : ℝ} (hl : 0 < l) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (ha : f l x = y) (hb : f l y = x) : y = 1/x := by
  have hdx := den_pos hl x
  have hdy := den_pos hl y
  rw [f, div_eq_iff hdx.ne'] at ha
  rw [f, div_eq_iff hdy.ne'] at hb
  have diff : num l x * den l y - num l y * den l x =
      (l-1)*(x-y)*(x+y)*(l*((x*y)^2+1)+(l+1)*(x^2+y^2)) := by
    unfold num den
    ring
  rw [ha, hb] at diff
  have ht : l < 1 := by
    have hz : (x-y) * (den l x * den l y +
        (l-1)*(x+y)*(l*((x*y)^2+1)+(l+1)*(x^2+y^2))) = 0 := by
      linarith only [diff]
    by_contra! hle
    have hl0 := sub_nonneg.mpr hle
    have hp : 0 < den l x * den l y +
        (l-1)*(x+y)*(l*((x*y)^2+1)+(l+1)*(x^2+y^2)) := by positivity
    exact mul_ne_zero (sub_ne_zero.mpr hxy) hp.ne' hz
  have prod : num l x * num l y - den l x * den l y =
      (l-1)*(x*y-1)*(x*y+1)*((l+1)*((x*y)^2+1)+l*(x^2+y^2)) := by
    unfold num den
    ring
  rw [ha, hb] at prod
  have hz : (x*y-1) * (den l x * den l y +
      (1-l)*(x*y+1)*((l+1)*((x*y)^2+1)+l*(x^2+y^2))) = 0 := by
    linarith only [prod]
  have hl1 := sub_pos.mpr ht
  have hp : 0 < den l x * den l y +
      (1-l)*(x*y+1)*((l+1)*((x*y)^2+1)+l*(x^2+y^2)) := by positivity
  rw [eq_div_iff hx.ne', mul_comm]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

/-- For this positive diagonal every non-fixed two-step return exchanges
reciprocal radii. This rules out missing two-cycles off the reciprocal branch. -/
theorem period_two_iff (hl : 0 < l) (hx : 0 < x) :
    f l (f l x) = x ↔ f l x = x ∨ f l x = 1/x := by
  constructor
  · intro h
    by_cases he : f l x = x
    · exact Or.inl he
    · exact Or.inr (cycle_swap hl hx (f_pos hl x) (Ne.symm he) rfl h)
  · rintro (h | h)
    · rw [h, h]
    · rw [h, reciprocal hl hx, h, one_div_one_div]

theorem swap_witness : f (2/5) 2 = 1/2 ∧ f (2/5) (1/2) = 2 := by
  norm_num [f, num, den]

/-- With the hinge excluded, the two-step returns occupy at most one
unordered reciprocal pair for each positive parameter. -/
theorem same_shell {y : ℝ} (hl : 0 < l) (hx : 0 < x) (hy : 0 < y)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1)
    (hfx : f l (f l x) = x) (hfy : f l (f l y) = y) : x = y ∨ x = 1/y := by
  have hsx := fold_gt hx hx1
  have hsy := fold_gt hy hy1
  apply (fold_eq_iff hx hy).mp
  rcases (period_two_iff hl hx).mp hfx with hfx | hfx <;>
    rcases (period_two_iff hl hy).mp hfy with hfy | hfy
  · have he := (fixed_iff hl hx hx1).mp hfx
    have hf := (fixed_iff hl hy hy1).mp hfy
    have hz : (fold x - fold y) * (fold x * fold y + 1) = 0 := by
      linarith only [congrArg (fun t => t * fold y) he, congrArg (fun t => t * fold x) hf]
    have hp := mul_pos (show 0 < fold x by linarith) (show 0 < fold y by linarith)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith only [hp]))
  · linarith only [(fixed_exists hl).mp ⟨x, hx, hx1, hfx⟩, (swap_exists hl).mp ⟨y, hy, hy1, hfy⟩]
  · linarith only [(swap_exists hl).mp ⟨x, hx, hx1, hfx⟩, (fixed_exists hl).mp ⟨y, hy, hy1, hfy⟩]
  · exact mul_left_cancel₀ hl.ne' (((swap_iff hl hx hx1).mp hfx).trans
      ((swap_iff hl hy hy1).mp hfy).symm)

/-! ## Static positive pair and the observer's starting convention -/

theorem split_diameter (a b : ℝ) : ((a+b)/2)^2 - ((a-b)/2)^2 = a*b := by ring

theorem carried_pair (q : ℝ) :
    let a := (48+q)/100
    let b := (508-10*q)/1000
    (a+b)/2 = 247/500 ∧ ((a-b)/2 = 0 ↔ q = 7/5) := by
  dsimp only
  constructor
  · ring
  · constructor <;> intro h <;> linarith

theorem layer_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (n : ℕ) :
    (f l)^[n] (a / Real.sqrt (a*b)) * (f l)^[n] (b / Real.sqrt (a*b)) = 1 := by
  have hs := Real.sqrt_pos.mpr (mul_pos ha hb)
  have h : b / Real.sqrt (a*b) = 1 / (a / Real.sqrt (a*b)) := by
    rw [one_div_div, div_eq_div_iff hs.ne' ha.ne', ← sq, Real.sq_sqrt (mul_pos ha hb).le,
      mul_comm b]
  rw [h]
  exact product_iterates hl (div_pos ha hs) n

end TriOctagon.Readouts.Reciprocal
