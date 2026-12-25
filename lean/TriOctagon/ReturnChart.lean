module

public import TriOctagon.ReturnSurface

/-! CA04 upper-surface chart. The azimuth update needs the half-angle pole
excluded in addition to off-axis motion. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ReturnChart
open Fading Real

def C (v : ℝ) := (1-v^2)/(1+v^2)
def S (v : ℝ) := 2*v/(1+v^2)
def chart (r z v : ℝ) : Point := (⟨r*C v,r*S v⟩,z)
def radial (r z v : ℝ) := z^2*S v - r*z*C v^2
def tangent (r z v : ℝ) := z^2*C v-r^2*S v+r*z*S v*C v
def vertical (r z v : ℝ) := r^2*C v^2-r*z*S v

theorem circle (v : ℝ) : C v^2+S v^2 = 1 := by
  unfold C S
  field_simp
  ring

theorem upper {c : ℝ} (hc : |c| < 1) (v : ℝ) :
    On (chart (1+c/2) (√(1-c^2)/2) v) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hc
  have h₃ : 0 ≤ 1-c^2 := by nlinarith
  have h (r z : ℝ) : ‖(chart r z v).1‖^2 = r^2 := by
    rw [Fading.sq]
    dsimp [chart]
    linear_combination r^2 * circle v
  have hz := h (1+c/2) (√(1-c^2)/2)
  constructor
  · nlinarith [norm_nonneg (chart (1+c/2) (√(1-c^2)/2) v).1]
  · have e := length_sq (chart (1+c/2) (√(1-c^2)/2) v)
    rw [hz] at e
    change _ = (√(1-c^2)/2)^2 + _ at e
    rw [div_pow,sq_sqrt h₃] at e
    nlinarith

def euler (r z v k : ℝ) := chart r z v + k • torque (chart r z v)

theorem resolve (r z v k : ℝ) :
    let a := r+k*radial r z v
    let b := k*tangent r z v
    let u := euler r z v k
    u.1.re = C v*a - S v*b ∧ u.1.im = S v*a + C v*b ∧
    u.2 = z+k*vertical r z v := by
  dsimp [euler,chart,radial,tangent,vertical,torque]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  constructor
  · linear_combination k*r*z*C v * circle v
  constructor
  · linear_combination -k*z^2 * circle v
  ring

theorem norm_plane (r z v k : ℝ) :
    ‖(euler r z v k).1‖^2 = (r+k*radial r z v)^2 + (k*tangent r z v)^2 := by
  obtain ⟨h₁,h₂,_⟩ := resolve r z v k
  rw [Fading.sq,h₁,h₂]
  generalize r+k*radial r z v = a
  generalize k*tangent r z v = b
  linear_combination (a^2+b^2)*circle v

theorem half {a b h v : ℝ} (he : h^2 = a^2+b^2) (hp : 0 < h+a)
    (hq : h+C v*a-S v*b ≠ 0) :
    1-v*(b/(h+a)) ≠ 0 ∧
    (S v*a+C v*b)/(h+C v*a-S v*b) = (v+b/(h+a))/(1-v*(b/(h+a))) := by
  have d : h+C v*a-S v*b = 2*(h+a-v*b)^2/((1+v^2)*(h+a)*2) := by
    unfold C S
    field_simp
    linear_combination v^2 * he
  have hn : h+a-v*b ≠ 0 := by
    intro ht
    apply hq
    rw [d,ht]
    simp
  have hw : 1-v*(b/(h+a)) ≠ 0 := by
    rw [← mul_div_assoc, one_sub_div hp.ne']
    exact div_ne_zero hn hp.ne'
  refine ⟨hw,?_⟩
  rw [div_eq_div_iff hq hw]
  unfold C S
  field_simp
  linear_combination -v*(1+v^2)*he

theorem coordinate_step {c : ℝ} (hc : |c| < 1) (v : ℝ) (f : ℕ) :
    let r := 1+c/2
    let z := √(1-c^2)/2
    let p := chart r z v
    let u := p + delta (1/32) p f
    let k := H (f/10)/320
    let a := r+k*radial r z v
    let b := k*tangent r z v
    let h := ‖u.1‖
    let w := b/(h+a)
    0 < h+a → h+u.1.re ≠ 0 →
      1-v*w ≠ 0 ∧ u.2/length u = (z+k*vertical r z v)/√(h^2+(z+k*vertical r z v)^2) ∧
      u.1.im/(h+u.1.re) = (v+w)/(1-v*w) := by
  intro r z p u k a b h w hp hq
  have e : u = euler r z v k := by
    have hf := (ReturnSurface.unclipped (upper hc v) f).2.1
    change p + delta (1/32) p f = p + k • torque p
    rw [delta,show coefficient (kick (1/32) p f) = 1 from hf,kick,smul_smul]
    unfold k
    congr 2
    ring
  have he : h^2 = a^2+b^2 := by unfold h; rw [e];exact norm_plane r z v k
  have eu : u.1.re = C v*a-S v*b ∧ u.1.im = S v*a+C v*b ∧
      u.2 = z+k*vertical r z v := by rw [e]; exact resolve r z v k
  rw [eu.1,← add_sub_assoc] at hq
  obtain ⟨hw,hg⟩ := half he hp hq
  refine ⟨hw,?_,?_⟩
  · have hs : length u = √(h^2+u.2^2) := by
      rw [add_comm,show u.2^2+h^2 = length u^2 from (length_sq u).symm,
        Real.sqrt_sq (show 0 ≤ length u from norm_nonneg _)]
    rw [hs,eu.2.2]
  · rw [eu.1,eu.2.1,← add_sub_assoc]; exact hg

end TriOctagon.ReturnChart
