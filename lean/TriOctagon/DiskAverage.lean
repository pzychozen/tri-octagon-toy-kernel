module

public import TriOctagon.Green

/-!
# GM06 C05. Centered Taylor averaging over a disk

A uniform radial second-derivative bound suffices. The first derivative
may be any fixed linear functional of the unit direction.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.DiskAverage
open Green MeasureTheory Real Set

private theorem increase {f g : ℝ → ℝ} {b r : ℝ}
    (d : ∀ t ∈ Icc 0 b, HasDerivAt f (g t) t)
    (h : ∀ t ∈ Icc 0 b, 0 ≤ g t) (hr : r ∈ Icc 0 b) : f 0 ≤ f r := by
  have hm : MonotoneOn f (Icc 0 b) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Icc 0 b) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => h t (interior_subset ht))
  exact hm ⟨le_rfl,hr.1.trans hr.2⟩ hr hr.1

private theorem upper {f g h : ℝ → ℝ} {b M r : ℝ}
    (d : ∀ t ∈ Icc 0 b, HasDerivAt f (g t) t)
    (e : ∀ t ∈ Icc 0 b, HasDerivAt g (h t) t)
    (u : ∀ t ∈ Icc 0 b, h t ≤ M) (hr : r ∈ Icc 0 b) :
    f r - f 0 - r*g 0 ≤ M*r^2/2 := by
  have h₁ (t) (ht : t ∈ Icc 0 b) : g t ≤ g 0 + M*t := by
    have hz := increase (f := fun x => M*x-g x) (g := fun x => M*1-h x)
      (fun x hx => ((hasDerivAt_id' x).const_mul M).sub (e x hx))
      (fun x hx => by linarith [u x hx]) ht
    linarith
  have h₂ := increase (f := fun x => M*x^2/2 + x*g 0 - f x)
    (g := fun x => M*x+g 0-g x) (b := b) (by
      intro x hx
      convert (((((hasDerivAt_id' x).pow 2).const_mul M).div_const 2).add
        ((hasDerivAt_id' x).mul_const (g 0))).sub (d x hx) using 1
      norm_num
      ring) (fun x hx => by linarith [h₁ x hx]) hr
  linarith

theorem taylor {f g h : ℝ → ℝ} {b M r : ℝ}
    (d : ∀ t ∈ Icc 0 b, HasDerivAt f (g t) t)
    (e : ∀ t ∈ Icc 0 b, HasDerivAt g (h t) t)
    (u : ∀ t ∈ Icc 0 b, |h t| ≤ M) (hr : r ∈ Icc 0 b) :
    |f r - f 0 - r*g 0| ≤ M*r^2/2 := by
  have h₁ := upper d e (fun x hx => (abs_le.mp (u x hx)).2) hr
  have h₂ := upper (f := fun x => -f x) (g := fun x => -g x) (h := fun x => -h x)
    (fun x hx => (d x hx).fun_neg) (fun x hx => (e x hx).fun_neg)
    (fun x hx => by linarith [(abs_le.mp (u x hx)).1]) hr
  exact abs_le.mpr ⟨by linarith,h₁⟩

def tilt (x y θ : ℝ) := x*cos θ + y*sin θ

theorem centered (x y : ℝ) : (∫ θ in (0:ℝ)..2*π, tilt x y θ) = 0 := by
  have hi : Continuous (tilt x y) := by unfold tilt; fun_prop
  have hd (t) : HasDerivAt (fun θ => x*sin θ - y*cos θ) (tilt x y t) t := by
    convert ((hasDerivAt_sin t).const_mul x).sub ((hasDerivAt_cos t).const_mul y) using 1
    unfold tilt
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp

structure Regular (H D E : Polar) (b c x y M : ℝ) : Prop where
  zero : ∀ θ ∈ Icc 0 (2*π), H 0 θ = c
  slope : ∀ θ ∈ Icc 0 (2*π), D 0 θ = tilt x y θ
  first : ∀ θ ∈ Icc 0 (2*π), ∀ r ∈ Icc 0 b, HasDerivAt (fun t => H t θ) (D r θ) r
  second : ∀ θ ∈ Icc 0 (2*π), ∀ r ∈ Icc 0 b, HasDerivAt (fun t => D t θ) (E r θ) r
  bound : ∀ θ ∈ Icc 0 (2*π), ∀ r ∈ Icc 0 b, |E r θ| ≤ M
  row : ∀ r ∈ Icc 0 b, IntervalIntegrable (H r) volume 0 (2*π)
  radial : IntervalIntegrable (fun r => r * (∫ θ in (0:ℝ)..2*π, H r θ)) volume 0 b

variable {H D E : Polar} {b c x y M : ℝ}

theorem row_bound (h : Regular H D E b c x y M) {r : ℝ} (hr : r ∈ Icc 0 b) :
    |(∫ θ in (0:ℝ)..2*π, H r θ) - 2*π*c| ≤ π*M*r^2 := by
  have hi : Continuous (tilt x y) := by unfold tilt; fun_prop
  have hp : (0:ℝ) ≤ 2*π := by positivity
  have ha := (h.row r hr).sub (intervalIntegrable_const (c := c))
  have ht := (hi.intervalIntegrable 0 (2*π) (μ := volume)).const_mul r
  have hh := ha.sub ht
  have hz : ∀ θ ∈ Icc 0 (2*π), |H r θ - c - r*tilt x y θ| ≤ M*r^2/2 := by
    intro θ ht'
    simpa only [h.zero θ ht',h.slope θ ht'] using
      taylor (h.first θ ht') (h.second θ ht') (h.bound θ ht') hr
  have hm := intervalIntegral.integral_mono_on hp hh.abs intervalIntegrable_const hz
  have he := (intervalIntegral.abs_integral_le_integral_abs hp).trans hm
  rw [intervalIntegral.integral_sub ha ht,
    intervalIntegral.integral_sub (h.row r hr) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,centered,intervalIntegral.integral_const,
    intervalIntegral.integral_const] at he
  simp only [sub_zero,smul_eq_mul,mul_zero] at he
  exact he.trans_eq (by ring)

theorem disk_bound (h : Regular H D E b c x y M) (hb : 0 < b) :
    |disk b H - π*b^2*c| ≤ π*M*b^4/4 := by
  have hd (t : ℝ) : HasDerivAt (fun s => π*s^2*c) (t*(2*π*c)) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul π).mul_const c using 1
    norm_num
    ring
  have he (t : ℝ) : HasDerivAt (fun s => π*M*s^4/4) (π*M*t^3) t := by
    convert (((hasDerivAt_id' t).pow 4).const_mul (π*M)).div_const 4 using 1
    norm_num
    ring
  have hi : IntervalIntegrable (fun t => t*(2*π*c)) volume 0 b :=
    (by fun_prop : Continuous (fun t : ℝ => t*(2*π*c))).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => π*M*t^3) volume 0 b :=
    (by fun_prop : Continuous (fun t : ℝ => π*M*t^3)).intervalIntegrable _ _
  have hm := intervalIntegral.integral_mono_on hb.le (h.radial.sub hi).abs hj
    (fun t ht => by
      rw [← mul_sub,abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (row_bound h ht) ht.1).trans_eq (by ring))
  have hs := (intervalIntegral.abs_integral_le_integral_abs hb.le).trans hm
  rw [intervalIntegral.integral_sub h.radial hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => he t) hj] at hs
  simpa [disk] using hs

theorem average_bound (h : Regular H D E b c x y M) (hb : 0 < b) :
    |average b H - c| ≤ b^2*M/4 := by
  have hp : 0 < π*b^2 := by positivity
  rw [average,show disk b H / (π*b^2) - c = (disk b H - π*b^2*c)/(π*b^2) by field_simp,
    abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (disk_bound h hb) hp.le).trans_eq (by field_simp)

end TriOctagon.DiskAverage
