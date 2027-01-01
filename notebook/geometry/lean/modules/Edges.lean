import Compass
/-! The two tests use only squared side lengths of a labelled triangle.
Modes and the optimizing origin enter the proof, not the tests. -/
noncomputable section
namespace TriOctagon.SideCompass
open Readouts VesicaOrigins OriginParity OriginQuarter DiagonalCompass
open scoped ComplexConjugate

def A (z : Triad) := Complex.normSq (z 1 - z 2)
def B (z : Triad) := Complex.normSq (z 2 - z 0)
def C (z : Triad) := Complex.normSq (z 0 - z 1)
def marked (z : Triad) := B z = C z ∨ 2*A z = B z+C z
def anyMark (z : Triad) := marked z ∨ A z = B z ∨ A z = C z ∨
  2*B z = A z + C z ∨ 2*C z = A z + B z
def V (z : Triad) := a z * conj (b z)

set_option maxHeartbeats 800000 in
theorem reV (z : Triad) : 18*(V z).re = B z+C z-2*A z := by
  simp [A,B,C,V,a,b,om,Complex.normSq_apply,div_eq_mul_inv]
  ring_nf
  norm_num [show Real.sqrt 3 ^ 2 = 3 by norm_num]
  ring

theorem imV (z : Triad) : 18*(V z).im = Real.sqrt 3 * (B z-C z) := by
  simp [B,C,V,a,b,om,Complex.normSq_apply,div_eq_mul_inv]
  ring

theorem contrasts {z : Triad} {p : ℂ} (op : optimal z p) (reg : plus z ≠ minus z) :
    ∃ c : ℝ, 0 < c ∧ 2*A z-B z-C z = c*(bearing z p ^ 2).re ∧
        Real.sqrt 3 * (C z-B z) = c*(bearing z p ^ 2).im := by
  have nz := ((regular z).mp reg).2
  have e : (Complex.normSq (b z) : ℂ) * bearing z p ^ 2 = -2 * V z := by
    rw [bearing_sq op reg,← Complex.mul_conj,OriginParity.shape,V]
    field_simp
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  norm_num at r i
  refine ⟨9*Complex.normSq (b z),mul_pos (by norm_num) (Complex.normSq_pos.mpr nz),?_,?_⟩
  · linarith only [r,reV z]
  · linarith only [i,imV z]

theorem marked_iff {z : Triad} {p : ℂ} (op : optimal z p) (reg : plus z ≠ minus z) :
    marked z ↔ (unit (bearing z p))^8 = 1 := by
  obtain ⟨c,h,r,i⟩ := contrasts op reg
  have n : Real.sqrt 3 ≠ 0 := by positivity
  have mul (x : ℝ) : (x = 0 ↔ c*x = 0) := (mul_eq_zero_iff_left h.ne').symm
  rw [← four_lines (bearing_ne op reg),mul (bearing z p ^ 2).re,← r,
      mul (bearing z p ^ 2).im,← i,mul_eq_zero_iff_left n]
  unfold marked
  constructor <;> rintro (e|e)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem all_algebra (U V W c x y : ℝ) (hc : 0 < c)
    (r : 2*U-V-W = c*x) (i : Real.sqrt 3*(W-V) = c*y) :
    ((V=W ∨ 2*U=V+W) ∨ U=V ∨ U=W ∨ 2*V=U+W ∨ 2*W=U+V) ↔
      (x=0 ∨ y=0 ∨ x^2-3*y^2=0 ∨ 3*x^2-y^2=0) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := by norm_num
  have e1 : c^2*(x^2-3*y^2) = 4*(2*V-(U+W))*(2*W-(U+V)) := by
    rw [mul_sub,← mul_pow,show c^2*(3*y^2)=3*(c*y)^2 by ring,← r,← i,
      mul_pow,h3]
    ring
  have e2 : c^2*(3*x^2-y^2) = 12*(U-V)*(U-W) := by
    rw [mul_sub,← mul_pow,show c^2*(3*x^2)=3*(c*x)^2 by ring,← r,← i,
      mul_pow,h3]
    ring
  have t : Real.sqrt 3 ≠ 0 := by positivity
  have nx := hc.ne'
  have nc := pow_ne_zero 2 nx
  have mul (u : ℝ) : (u = 0 ↔ c*u = 0) := (mul_eq_zero_iff_left nx).symm
  have sqmul (u : ℝ) : (u = 0 ↔ c^2*u = 0) := (mul_eq_zero_iff_left nc).symm
  rw [mul x,← r,mul y,← i,sqmul (x^2-3*y^2),e1,sqmul (3*x^2-y^2),e2]
  simp only [mul_eq_zero,show (4:ℝ) ≠ 0 by norm_num,
    show (12:ℝ) ≠ 0 by norm_num,t,false_or,sub_eq_iff_eq_add]
  grind

theorem rays (d : ℂ) (nz : d ≠ 0) :
    ((d^2).re=0 ∨ (d^2).im=0 ∨ (d^2).re^2-3*(d^2).im^2=0 ∨
    3*(d^2).re^2-(d^2).im^2=0) ↔ unit d ^ 24 = 1 := by
  rw [← ray_power nz 12,show d^12=((d^2)^3)^2 by ring]
  generalize d^2 = u
  have e : ((u^3)^2).im = 2*u.re*u.im*(u.re^2-3*u.im^2)*(3*u.re^2-u.im^2) := by
    simp [pow_succ]
    ring
  rw [e]
  simp only [mul_eq_zero,show (2:ℝ) ≠ 0 by norm_num,false_or]
  tauto

theorem all_iff {z : Triad} {p : ℂ} (op : optimal z p) (reg : plus z ≠ minus z) :
    anyMark z ↔ unit (bearing z p) ^ 24 = 1 := by
  obtain ⟨c,h,r,i⟩ := contrasts op reg
  exact (all_algebra _ _ _ _ _ _ h r i).trans (rays _ (bearing_ne op reg))

end TriOctagon.SideCompass
