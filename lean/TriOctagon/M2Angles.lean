module

public import TriOctagon.M2Series
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue

/-! Local expansions for the native angular operations. -/
@[expose] public section
noncomputable section
namespace TriOctagon.M2Series
open Filter Topology
variable {f : ℝ → ℝ} {a b : ℝ}

theorem bounded_error {n : ℕ} (h : ∀ᶠ t in 𝓝 (0 : ℝ), |f t| ≤ |t|^n) :
    ∃ r : ℝ → ℝ, Bound r ∧ ∀ᶠ t in 𝓝 (0 : ℝ), f t = t^n*r t := by
  refine ⟨fun t => f t/t^n, ⟨1, ?_⟩, ?_⟩
  · filter_upwards [h] with t ht
    rw [abs_div,abs_pow]
    by_cases hh : |t|^n = 0
    · simp [hh]
    exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hh))).mpr ht
  · filter_upwards [h] with t ht
    by_cases hh : t^n = 0
    · rw [← abs_pow,hh,abs_zero,abs_nonpos_iff] at ht
      simp [ht]
    rw [mul_div_cancel₀ _ hh]

theorem atan_error (x : ℝ) :
    |Real.arctan x - (x - (1/3)*x^3)| ≤ |x|^5 := by
  let F := fun t : ℝ => Real.arctan (t*x) - (t*x - (1/3)*(t*x)^3)
  let D := fun t : ℝ => x*(t*x)^4/(1+(t*x)^2)
  have hf (t : ℝ) : HasDerivAt F (D t) t := by
    have ht := (hasDerivAt_id' t).mul_const x
    have hp := (Real.hasDerivAt_arctan (t*x)).comp t ht
    unfold D F
    convert hp.sub (ht.sub ((ht.pow 3).const_mul (1/3))) using 1
    · rfl
    simp only [one_mul]
    field_simp
    ring
  have hd (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖D t‖ ≤ |x|^5 := by
    unfold D
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_mul,abs_of_nonneg ht.1,
      abs_of_pos (by positivity : 0 < 1+(t*x)^2),div_le_iff₀ (by positivity)]
    calc
      _ ≤ |x| *(1*|x|)^4 := by
        have ht0 := ht.1
        gcongr
        exact ht.2.le
      _ = |x|^5 := by ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by nlinarith [sq_nonneg (t*x)])
  simpa [F,Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f:=F) (f':=D) (fun t _ => (hf t).hasDerivWithinAt) hd

theorem O3.cubic (h : O3 f a b) {F : ℝ → ℝ} (p : ℝ)
    (err : ∀ᶠ u in 𝓝 (0:ℝ), |F u - (u - p*u^3)| ≤ |u|^5) :
    O3 (fun t => F (f t)) a (b-p*a^3) := by
  obtain ⟨r,hr,H⟩ := bounded_error (f:=fun u => F u-(u-p*u^3)) err
  have L := h.limit
  obtain ⟨q,hq,Q⟩ := h
  have hq' := Bound.of_limit hq.limit
  have he := hq.sub (((hq.mul hq).mul hq).shift.scale p)
  have he' := he.perturb ((hq'.pow 5).mul (hr.comp L))
  rw [mul_zero,sub_zero,show a*a*a=a^3 by ring] at he'
  refine ⟨_,he',?_⟩
  filter_upwards [Q,L.eventually H] with t s u
  change F (f t) - (f t - p*(f t)^3) = (f t)^5*r (f t) at u
  rw [sub_eq_iff_eq_add.mp u,s]
  ring

private theorem small : ∀ᶠ t in 𝓝 (0:ℝ), |t| ≤ 1 := by
  filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num),gt_mem_nhds (show (0:ℝ)<1 by norm_num)]
    with t h k using (abs_lt.mpr ⟨h,k⟩).le

theorem O3.sin (h : O3 f a b) : O3 (fun t => Real.sin (f t)) a (b-a^3/6) := by
  rw [show a^3/6 = 1/6*a^3 by ring]
  apply h.cubic (F:=Real.sin) (1/6)
  filter_upwards [small] with x hx
  have k := Real.abs_sin_sub_sum_range_le hx 2
  norm_num [Finset.sum_range_succ,Nat.factorial] at k
  convert k.trans (show |x|^5/120 ≤ |x|^5 by linarith [show 0 ≤ |x|^5 by positivity]) using 2
  congr 1
  ring

theorem O3.atan (h : O3 f a b) : O3 (fun t => Real.arctan (f t)) a (b-a^3/3) := by
  rw [show a^3/3 = 1/3*a^3 by ring]
  exact h.cubic _ (Eventually.of_forall atan_error)

theorem O3.cos (h : O3 f a b) : E2 (fun t => Real.cos (f t)) 1 (-(a*a)/2) := by
  have err : ∀ᶠ u in 𝓝 (0:ℝ), |Real.cos u - (1 - (1/2)*(u*u))| ≤ |u|^4 := by
    filter_upwards [small] with x hx
    have k := Real.abs_cos_sub_sum_range_le hx 2
    norm_num [Finset.sum_range_succ,Nat.factorial] at k
    convert k.trans (show |x|^4/24 ≤ |x|^4 by linarith [show 0 ≤ |x|^4 by positivity]) using 2
    congr 1
    ring
  obtain ⟨r,hr,H⟩ := bounded_error (f:=fun u => Real.cos u-(1-(1/2)*(u*u))) err
  have L := h.limit
  have he := (E2.const 1).sub ((h.mulOdd h).scale (1/2))
  obtain ⟨q,hq,Q⟩ := h
  have he' := he.perturb (((Bound.of_limit hq.limit).pow 4).mul (hr.comp L))
  rw [mul_zero,sub_zero,show 0-(1/2)*(a*a) = -(a*a)/2 by ring] at he'
  apply he'.congr
  filter_upwards [Q,L.eventually H] with t s u
  change Real.cos (f t) - (1-(1/2)*(f t*f t)) = (f t)^4*r (f t) at u
  rw [sub_eq_iff_eq_add.mp u,s]
  ring

theorem arg_jet {z : ℝ → ℂ} {c d : ℝ}
    (hr : E2 (fun t => (z t).re) a b) (hi : O3 (fun t => (z t).im) c d) (ha : 0 < a) :
    O3 (fun t => (z t).arg) (c/a) ((d-b*(c/a))/a-(c/a)^3/3) := by
  apply (hi.divEven hr ha).atan.congr
  filter_upwards [hr.limit.eventually (lt_mem_nhds ha)] with t h
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [← Complex.tan_arg,Real.arctan_tan hh.1 hh.2]

theorem norm_jet {z : ℝ → ℂ} {c d : ℝ}
    (hr : E2 (fun t => (z t).re) a b) (hi : O3 (fun t => (z t).im) c d) (ha : 0 < a) :
    E2 (fun t => ‖z t‖) a (b+c*c/(2*a)) := by
  have he := ((hr.mul hr).add (hi.mulOdd hi))
  rw [add_zero] at he
  have hs := he.sqrt (by positivity)
  rw [Real.sqrt_mul_self ha.le,show (b*a+a*b+c*c)/(2*a) = b+c*c/(2*a) by field_simp; ring] at hs
  simpa only [Complex.norm_def,Complex.normSq_apply] using hs

end TriOctagon.M2Series
