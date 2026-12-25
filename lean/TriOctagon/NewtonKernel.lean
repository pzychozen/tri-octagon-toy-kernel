module

public import TriOctagon.KernBound

/-!
# GM04 C22. Differentiating the Newton kernel

The Euclidean operator norm bound is stated on arbitrary unit input
and test vectors. The path velocity in the second derivative is fixed.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonKernel
open Stores MomentLaw Forces KernBound

def invR (k : ℕ) (x : V) := 1 / magnitude x ^ k
def grad (x a : V) := -dot x a * invR 3 x
def hess (x a b : V) := 3 * dot x a * dot x b * invR 5 x - dot a b * invR 3 x
def first (x v a b : V) :=
  3 * (dot v a * dot x b + dot x a * dot v b) * invR 5 x -
    15 * dot x a * dot x b * dot x v * invR 7 x +
    3 * dot a b * dot x v * invR 5 x

theorem unit_sq {x : V} (hp : 0 < magnitude x) : dot (unit x) (unit x) = 1 := by
  have he : dot x x = (magnitude x)^2 := (Real.sq_sqrt (positive _)).symm
  have hu : dot (unit x) (unit x) = (magnitude x)⁻¹^2 * dot x x := by
    simp only [dot,unit,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hu,he]
  field_simp

section Path

variable {x : ℝ → V} {v : V} {t : ℝ}

theorem d_dot (a : V) (hx : HasDerivAt x v t) :
    HasDerivAt (fun s => dot (x s) a) (dot v a) t := by
  simpa [dot] using dot_rate hx (hasDerivAt_const t a)

theorem inverse_rate (k : ℕ) (hk : 0 < k) (hx : HasDerivAt x v t)
    (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => invR k (x s))
      (-(k : ℝ) * dot (x t) v * invR (k+2) (x t)) t := by
  unfold invR
  convert (hasDerivAt_const t (1 : ℝ)).fun_div ((radius_rate hx hp).pow k)
    (pow_ne_zero _ hp.ne') using 1
  simp only [Pi.pow_apply]
  rw [pow_add,show magnitude (x t)^(k-1) = magnitude (x t)^k/magnitude (x t) by
    rw [eq_div_iff hp.ne',← pow_succ,Nat.sub_add_cancel hk]]
  field_simp
  ring

theorem newton_rate (hx : HasDerivAt x v t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => 1/magnitude (x s)) (grad (x t) v) t := by
  simpa [grad,invR] using inverse_rate 1 (by decide) hx hp

theorem hessian_rate (a : V) (hx : HasDerivAt x v t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => grad (x s) a) (hess (x t) v a) t := by
  convert (d_dot a hx).fun_neg.mul (inverse_rate 3 (by decide) hx hp) using 1
  · rfl
  norm_num [hess]
  ring

theorem first_rate (a b : V) (hx : HasDerivAt x v t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => hess (x s) a b) (first (x t) v a b) t := by
  have h₁ := (((d_dot a hx).const_mul 3).mul (d_dot b hx)).mul (inverse_rate 5 (by decide) hx hp)
  have h₂ := (inverse_rate 3 (by decide) hx hp).const_mul (dot a b)
  convert h₁.sub h₂ using 1
  · rfl
  norm_num [first]
  ring

theorem second_rate (a b : V) (hx : HasDerivAt x v t) (hp : 0 < magnitude (x t)) :
    HasDerivAt (fun s => first (x s) v a b)
      (form (unit (x t)) v a b / magnitude (x t)^5) t := by
  have hr := inverse_rate 5 (by decide) hx hp
  have hl := ((d_dot b hx).const_mul (dot v a)).add ((d_dot a hx).mul_const (dot v b))
  have h₁ := (hl.const_mul 3).mul hr
  have h₂ := ((((d_dot a hx).const_mul 15).mul (d_dot b hx)).mul (d_dot v hx)).mul
    (inverse_rate 7 (by decide) hx hp)
  have h₃ := ((d_dot v hx).const_mul (3*dot a b)).mul hr
  convert (h₁.sub h₂).add h₃ using 1
  · rfl
  norm_num [form,unit,dot_scale,invR,Pi.add_apply]
  field_simp
  ring

end Path

theorem bound {x a b : V} (hp : 0 < magnitude x) (ha : dot a a = 1) (hb : dot b b = 1)
    (v : V) :
    |deriv (fun s : ℝ => first (x + s • v) v a b) 0| ≤
      24 * dot v v / magnitude x ^ 5 := by
  have h : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd := second_rate a b h (by simpa)
  simp only [zero_smul,add_zero] at hd
  rw [hd.deriv,abs_div, abs_of_pos (show 0 < magnitude x ^ 5 by positivity)]
  exact div_le_div_of_nonneg_right (bilinear (unit_sq hp) ha hb v) (by positivity)

theorem derivative_bound {x a b : V} (hp : 0 < magnitude x)
    (ha : dot a a = 1) (hb : dot b b = 1) (v : V) :
    |deriv (deriv (fun s : ℝ => hess (x + s • v) a b)) 0| ≤
      24 * dot v v / magnitude x ^ 5 := by
  have h (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  have hr := (radius_rate (h 0) (by simpa)).continuousAt
  have he : deriv (fun s : ℝ => hess (x + s • v) a b) =ᶠ[nhds 0]
      fun s : ℝ => first (x + s • v) v a b := by
    filter_upwards [hr.eventually (lt_mem_nhds (by simpa : 0 < magnitude (x + (0 : ℝ) • v)))]
      with t ht
    exact (first_rate a b (h t) ht).deriv
  rw [he.deriv_eq]
  exact bound hp ha hb v

theorem project {n : V} (hn : dot n n = 1) (v : V) :
    |dot n v| ≤ magnitude v := by
  rw [magnitude,← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simpa [hn] using cauchy n v

theorem first_bound {x a b : V} (hp : 0 < magnitude x)
    (ha : dot a a = 1) (hb : dot b b = 1) (v : V) :
    |first x v a b| ≤ 24*magnitude v / magnitude x^4 := by
  let n := unit x
  have hn : dot n n = 1 := unit_sq hp
  have hu (p : V) (h : dot p p = 1) : magnitude p = 1 := by simp [magnitude,h]
  have hv (p : V) (h : dot p p = 1) : |dot v p| ≤ magnitude v := by
    rw [show dot v p = dot p v by unfold dot; ring]
    exact project h v
  have hj (p : V) (h : dot p p = 1) : |dot n p| ≤ 1 := (project hn p).trans_eq (hu p h)
  have m : |dot v a * dot n b| ≤ magnitude v := by
    simpa only [mul_one, ← abs_mul] using
      mul_le_mul (hv a ha) (hj b hb) (abs_nonneg _) (Real.sqrt_nonneg _)
  have l : |dot n a * dot v b| ≤ magnitude v := by
    simpa only [one_mul, ← abs_mul] using
      mul_le_mul (hj a ha) (hv b hb) (abs_nonneg _) zero_le_one
  have r : |dot n a * dot n b * dot n v| ≤ magnitude v := by
    have h : |dot n a * dot n b| ≤ 1 := by
      simpa only [one_mul,← abs_mul] using
        mul_le_mul (hj a ha) (hj b hb) (abs_nonneg _) zero_le_one
    simpa only [one_mul,← abs_mul] using
      mul_le_mul h (project hn v) (abs_nonneg _) zero_le_one
  have w : |dot a b * dot n v| ≤ magnitude v := by
    simpa only [one_mul,← abs_mul] using
      mul_le_mul ((project ha b).trans_eq (hu b hb)) (project hn v) (abs_nonneg _) zero_le_one
  have he : first x v a b = (3*(dot v a*dot n b+dot n a*dot v b) -
      15*(dot n a*dot n b*dot n v) + 3*(dot a b*dot n v)) / magnitude x^4 := by
    simp only [first,n,unit,dot_scale,invR]
    field_simp
  rw [he,abs_div,abs_of_pos (show 0 < magnitude x^4 by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le] at *
  constructor <;> linarith

end TriOctagon.NewtonKernel
