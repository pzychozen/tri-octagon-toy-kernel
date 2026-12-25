module

public import TriOctagon.NewtonSmooth

/-! # Laplacian of the softened kernel via compactly supported fluxes. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonProof
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields RadialSource Real Set
open scoped ContDiff

def den (t : ℝ) (x : V) := √(dot x x + t^2)
def soft (t : ℝ) (x : V) := 1 / den t x
def source (t : ℝ) (x : V) := 3*t^2/(den t x)^5
def slope (t : ℝ) (i : Fin 3) (x : V) := x i/(den t x)^3
def second (t : ℝ) (i : Fin 3) (x : V) :=
  -1/(den t x)^3 + 3*(x i)^2/(den t x)^5

variable {t s : ℝ} {i : Fin 3} {p : ℝ → V}

theorem den_sq (t : ℝ) (x : V) : den t x ^ 2 = dot x x + t^2 :=
  Real.sq_sqrt (add_nonneg (KernBound.positive x) (sq_nonneg _))

theorem den_pos (ht : 0 < t) (x : V) : 0 < den t x :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (KernBound.positive x) (sq_pos_of_pos ht))

theorem den_cont (t : ℝ) : Continuous (den t) := by
  unfold den dot
  fun_prop

theorem soft_cont (ht : 0 < t) : Continuous (soft t) :=
  continuous_const.div (den_cont t) (fun x => (den_pos ht x).ne')

theorem second_cont (ht : 0 < t) (i : Fin 3) : Continuous (second t i) := by
  unfold second
  exact (continuous_const.div ((den_cont t).pow 3) (fun x => pow_ne_zero _ (den_pos ht x).ne')).add
    ((continuous_const.mul ((continuous_apply i).pow 2)).div ((den_cont t).pow 5)
      (fun x => pow_ne_zero _ (den_pos ht x).ne'))

theorem den_rate (ht : 0 < t) (hp : HasDerivAt p (-axis i) s) :
    HasDerivAt (fun y => den t (p y)) (-(p s i) / den t (p s)) s := by
  have h := ((Forces.dot_rate hp hp).add_const (t^2)).sqrt
    (Real.sqrt_pos.mp (den_pos ht (p s))).ne'
  have he : dot (-axis i) (p s) + dot (p s) (-axis i) = -2 * p s i := by
    fin_cases i <;> simp [dot,axis] <;> ring
  rw [he] at h
  convert! h using 1
  unfold den
  ring

theorem soft_rate (ht : 0 < t) (hp : HasDerivAt p (-axis i) s) :
    HasDerivAt (fun y => soft t (p y)) (slope t i (p s)) s := by
  convert! (hasDerivAt_const s (1:ℝ)).fun_div (den_rate ht hp) (den_pos ht _).ne' using 1
  unfold slope
  have := den_pos ht (p s)
  field_simp
  ring

theorem slope_rate (ht : 0 < t) (hp : HasDerivAt p (-axis i) s) :
    HasDerivAt (fun y => slope t i (p y)) (second t i (p s)) s := by
  have h : HasDerivAt (fun y => p y i) (-1) s := by
    simpa [axis] using (hasDerivAt_pi.mp hp i)
  convert! h.fun_div ((den_rate ht hp).pow 3) (pow_ne_zero _ (den_pos ht _).ne') using 1
  simp only [second,Pi.pow_apply]
  have := den_pos ht (p s)
  field_simp
  ring

theorem trace_second (ht : 0 < t) (x : V) :
    second t 0 x + second t 1 x + second t 2 x = -source t x := by
  unfold second source
  have := den_pos ht x
  field_simp
  have h := den_sq t x
  unfold dot at h
  nlinarith

theorem support_vanishes {f : Scalar} (h : HasCompactSupport f) (i : Fin 3) :
    Vanishes f (axis i) := by
  obtain ⟨a,ha⟩ := (IsCompact.image (show IsCompact (tsupport f) from h) radius_continuous).bddAbove
  apply vanishes (a:=a)
  intro x hx
  by_contra hn
  exact hx.not_ge (ha (mem_image_of_mem magnitude (subset_tsupport f hn)))

theorem compact_mul {f g : Scalar} (hf : cloud f) (hg : Continuous g) :
    Integrable (fun u => f u * g u) :=
  (hf.1.continuous.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hf.2)

theorem parts_twice {f : Scalar} (hf : cloud f) (ht : 0 < t) (i : Fin 3) (x : V) :
    (∫ u, d i (d i f) u * soft t (x-u)) = ∫ u, f u * second t i (x-u) := by
  let F (u : V) := d i f u * soft t (x-u) - f u * slope t i (x-u)
  let D (u : V) := d i (d i f) u * soft t (x-u) - f u * second t i (x-u)
  have hn : axis i ≠ 0 := by
    intro he
    have := congrFun he i
    simp [axis] at this
  have hA := compact_mul (d_cloud (d_cloud hf i) i)
    ((soft_cont ht).comp (show Continuous (fun u : V => x-u) by fun_prop))
  have hB := compact_mul hf
    ((second_cont ht i).comp (show Continuous (fun u : V => x-u) by fun_prop))
  have hF : HasCompactSupport F := by
    apply HasCompactSupport.sub (f:=fun u => d i f u * soft t (x-u))
      (f':=fun u => f u * slope t i (x-u))
    · exact HasCompactSupport.mul_right (d_cloud hf i).2
    · exact HasCompactSupport.mul_right hf.2
  have hD (u : V) (r : ℝ) :
      HasDerivAt (fun s : ℝ => F (u+s • axis i)) (D (u+r • axis i)) r := by
    have h : HasDerivAt (fun s : ℝ => u+s • axis i) (axis i) r := by
      simpa using ((hasDerivAt_id' r).smul_const (axis i)).const_add u
    have hu := h.const_sub x
    have h₁ := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h)
    have h₂ := (((d_cloud hf i).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h)
    convert! (h₂.mul (soft_rate ht hu)).sub (h₁.mul (slope_rate ht hu)) using 1
    simp only [D,d,Function.comp_apply]
    ring
  have h := flux_zero hn hD (hA.sub hB) (support_vanishes hF i)
  exact sub_eq_zero.mp ((integral_sub hA hB).symm.trans h)

theorem green {f : Scalar} (hf : cloud f) (ht : 0 < t) (x : V) :
    (∫ u, lap f u * soft t (x-u)) = -(∫ u, f u * source t (x-u)) := by
  let A (i : Fin 3) (u : V) := d i (d i f) u * soft t (x-u)
  let B (i : Fin 3) (u : V) := f u * second t i (x-u)
  have hA (i : Fin 3) : Integrable (A i) := compact_mul (d_cloud (d_cloud hf i) i)
    ((soft_cont ht).comp (show Continuous (fun u : V => x-u) by fun_prop))
  have hB (i : Fin 3) : Integrable (B i) := compact_mul hf
    ((second_cont ht i).comp (show Continuous (fun u : V => x-u) by fun_prop))
  have e : ∀ i, (∫ u, A i u) = ∫ u, B i u := fun i => parts_twice hf ht i x
  have a : (fun u => lap f u * soft t (x-u)) = A 0 + A 1 + A 2 := by
    funext u
    simp only [lap,add_mul,A,Pi.add_apply]
  have b : (fun u => -(f u * source t (x-u))) = B 0 + B 1 + B 2 := by
    funext u
    simp only [B,Pi.add_apply,← mul_add,trace_second ht,mul_neg]
  rw [← integral_neg,a,b]
  change (∫ u, (A 0 + A 1) u + A 2 u) = ∫ u, (B 0 + B 1) u + B 2 u
  rw [integral_add ((hA 0).add (hA 1)) (hA 2), integral_add ((hB 0).add (hB 1)) (hB 2)]
  simp only [Pi.add_apply,integral_add (hA 0) (hA 1),integral_add (hB 0) (hB 1),e]

end TriOctagon.NewtonProof
