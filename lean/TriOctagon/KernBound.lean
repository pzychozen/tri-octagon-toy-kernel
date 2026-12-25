module

public import TriOctagon.Forces

/-!
# GM04 C22. A coordinate-free quadratic bound

The transverse Gram inequality replaces the rotation into an eigenbasis.
Polarization then bounds every matrix element between unit vectors.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.KernBound
open Stores

theorem positive (v : V) : 0 ≤ dot v v := by
  unfold dot
  nlinarith [sq_nonneg (v 0),sq_nonneg (v 1),sq_nonneg (v 2)]

theorem cauchy (x y : V) : (dot x y)^2 ≤ dot x x * dot y y := by
  have h : dot x x * dot y y - (dot x y)^2 =
      (x 0*y 1-x 1*y 0)^2 + (x 1*y 2-x 2*y 1)^2 + (x 2*y 0-x 0*y 2)^2 := by
    unfold dot
    ring
  exact sub_nonneg.mp (h.symm ▸ by positivity)

theorem transverse {n : V} (hn : dot n n = 1) (v a : V) :
    (dot v a - dot n v * dot n a)^2 ≤
      (dot v v - (dot n v)^2)*(dot a a - (dot n a)^2) := by
  let f := fun u : V => u - dot n u • n
  have hep (u w : V) : dot (f u) (f w) = dot u w - dot n u * dot n w := by
    have h : dot (f u) (f w) =
        dot u w - 2 * dot n u * dot n w + dot n n * dot n u * dot n w := by
      simp only [f,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [h,hn]
    ring
  simpa only [hep,sq] using cauchy (f v) (f a)

private theorem mixed {a b c : ℝ} (h : 0 ≤ a+b) (h₂ : c^2 ≤ 4*a*b) : |c| ≤ a+b := by
  apply le_of_sq_le_sq _ h
  rw [sq_abs]
  nlinarith [sq_nonneg (a-b)]

private theorem transverse_bound {x y t s z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y) :
    |(3*x-12*t^2)*y + 6*z^2 - 48*t*s*z + (24*t^2-12*x)*s^2| ≤
      24*(x+t^2)*(y+s^2) := by
  have h : (48*t*s*z)^2 ≤ 4 * (24*t^2*y) * (24*x*s^2) := by
    convert mul_le_mul_of_nonneg_left hz (sq_nonneg (48*t*s)) using 1 <;> ring
  have hlo : |48*t*s*z| ≤ (27*x+12*t^2)*y + (12*x+48*t^2)*s^2 := by
    apply mixed (by positivity)
    refine h.trans ?_
    apply sub_nonneg.mp
    rw [show 4*((27*x+12*t^2)*y)*((12*x+48*t^2)*s^2) - 4*(24*t^2*y)*(24*x*s^2)
      = 4*y*s^2*(324*x^2+864*x*t^2+576*t^4) by ring]
    positivity
  have hhi : |48*t*s*z| ≤ (15*x+36*t^2)*y + 36*x*s^2 := by
    apply mixed (by positivity)
    refine h.trans ?_
    apply sub_nonneg.mp
    rw [show 4*((15*x+36*t^2)*y)*(36*x*s^2) - 4*(24*t^2*y)*(24*x*s^2)
      = 4*y*s^2*(540*x^2+720*x*t^2) by ring]
    positivity
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hlo).2,sq_nonneg z],
    by linarith [(abs_le.mp hhi).1]⟩

/-- Scaled fourth derivative applied to v,v,a,b at a unit direction n. -/
def form (n v a b : V) :=
  6*dot v a*dot v b - 30*dot n v*(dot v a*dot n b + dot n a*dot v b) +
  (105*(dot n v)^2-15*dot v v)*dot n a*dot n b +
  (3*dot v v-15*(dot n v)^2)*dot a b

theorem diagonal {n : V} (hn : dot n n = 1) (v a : V) :
    |form n v a a| ≤ 24*dot v v*dot a a := by
  have h (u : V) : 0 ≤ dot u u - (dot n u)^2 := by
    apply sub_nonneg.mpr
    simpa [hn] using cauchy n u
  convert transverse_bound (t := dot n v) (s := dot n a) (h v) (h a)
      (transverse hn v a) using 1
  · congr 1
    unfold form
    ring
  · ring

theorem bilinear {n a b : V} (hn : dot n n = 1) (ha : dot a a = 1) (hb : dot b b = 1)
    (v : V) : |form n v a b| ≤ 24*dot v v := by
  have p (u : V) : dot u (a+b) = dot u a + dot u b ∧ dot u (a-b) = dot u a - dot u b := by
    simp only [dot,Pi.add_apply,Pi.sub_apply]
    constructor <;> ring
  have e : dot (a+b) (a+b) + dot (a-b) (a-b) = 4 := by
    rw [show dot (a+b) (a+b) + dot (a-b) (a-b) = 2*(dot a a+dot b b) by
          simp only [dot,Pi.add_apply,Pi.sub_apply]; ring,ha,hb]
    norm_num
  have q : dot (a+b) (a+b) - dot (a-b) (a-b) = 4*dot a b := by
    simp only [dot,Pi.add_apply,Pi.sub_apply]
    ring
  have pol : form n v (a+b) (a+b) - form n v (a-b) (a-b) = 4*form n v a b := by
    unfold form
    rw [(p v).1,(p n).1,(p v).2,(p n).2,sub_eq_iff_eq_add.mp q]
    ring
  have h := (abs_sub _ _).trans (add_le_add (diagonal hn v (a+b)) (diagonal hn v (a-b)))
  rw [pol,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),← mul_add,e] at h
  linarith

end TriOctagon.KernBound
