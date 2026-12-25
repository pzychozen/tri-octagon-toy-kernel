module

public import TriOctagon.Monomial

/-! SCC01. Coordinates in the stated orthonormal transverse frame and axis.
The arbitrary transverse direction (p,q) has squared norm one. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Tilt
open scoped ComplexConjugate

def dot (v w : ℂ × ℂ × ℂ) : ℂ :=
  conj v.1 * w.1 + conj v.2.1 * w.2.1 + conj v.2.2 * w.2.2

def first (h : ℝ) : ℂ × ℂ × ℂ := (Real.cos h,Real.sin h,0)
def last (h : ℝ) : ℂ × ℂ × ℂ := (-Real.sin h,Real.cos h,0)
def middle (e : ℝ) (p q : ℂ) : ℂ × ℂ × ℂ :=
  (Real.sin e*p,Real.sin e*q,Real.cos e)

theorem frames (h : ℝ) :
    dot (first h) (first h) = 1 ∧ dot (last h) (last h) = 1 ∧
    dot (first h) (last h) = 0 := by
  have hh := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq h)
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at hh
  simp only [dot,first,last,map_neg,Complex.conj_ofReal,map_zero,mul_zero,add_zero]
  exact ⟨by linear_combination hh,by linear_combination hh,by ring⟩

theorem literal_direction (p q : ℝ) :
    let v := fun t : ℝ => Complex.exp (t * Complex.I) / (Real.sqrt 2 : ℂ)
    ‖v p‖^2 + ‖v q‖^2 = 1 := by
  simp only [norm_div,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    div_pow,sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem norm_middle {p q : ℂ} (hp : ‖p‖^2 + ‖q‖^2 = 1) (e : ℝ) :
    dot (middle e p q) (middle e p q) = 1 := by
  have h : conj p*p + conj q*q = 1 := by
    simp only [mul_comm (conj p),mul_comm (conj q),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,← Complex.ofReal_add,hp,Complex.ofReal_one]
  have he := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq e)
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at he
  simp only [dot,middle,map_mul,Complex.conj_ofReal]
  linear_combination (Real.sin e : ℂ)^2 * h + he

theorem obstruction {p q : ℂ} (hp : ‖p‖^2 + ‖q‖^2 = 1) (e h : ℝ) :
    ‖dot (first h) (middle e p q)‖^2 + ‖dot (last h) (middle e p q)‖^2 =
      Real.sin e ^ 2 := by
  have hh := congrArg Complex.ofReal (Real.sin_sq_add_cos_sq h)
  have hd := congrArg Complex.ofReal hp
  simp only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at hh
  simp only [Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    Complex.ofReal_one] at hd
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
    Complex.ofReal_pow,dot,first,last,middle,map_mul,map_zero,map_add,map_neg,
    Complex.conj_ofReal]
  linear_combination (Real.sin e : ℂ)^2 * ((p*conj p+q*conj q) * hh + hd)

theorem orthogonal_iff {p q : ℂ} (hp : ‖p‖^2 + ‖q‖^2 = 1) (e h : ℝ) :
    dot (first h) (middle e p q) = 0 ∧ dot (last h) (middle e p q) = 0 ↔
      Real.sin e = 0 := by
  constructor
  · rintro ⟨ha,hb⟩
    have ht := obstruction hp e h
    simp [ha,hb] at ht
    exact sq_eq_zero_iff.mp ht.symm
  · intro he
    simp [dot,middle,he,first,last]

theorem orthonormal_iff {p q : ℂ} (hp : ‖p‖^2 + ‖q‖^2 = 1) (e h : ℝ) :
    let x := first h
    let y := middle e p q
    let z := last h
    (dot x x = 1 ∧ dot y y = 1 ∧ dot z z = 1 ∧ dot x z = 0 ∧
      dot x y = 0 ∧ dot z y = 0) ↔ Real.sin e = 0 := by
  obtain ⟨hx,hz,hxz⟩ := frames h
  simp only [hx,norm_middle hp,hz,hxz,true_and,orthogonal_iff hp]

theorem gram_poly {p q : ℂ} (hp : ‖p‖^2 + ‖q‖^2 = 1) (e h t : ℝ) :
    let a := dot (first h) (middle e p q)
    let b := dot (last h) (middle e p q)
    (t-1)^3-(t-1)*‖a‖^2-(t-1)*‖b‖^2 =
    (t-1)*(t-(1+|Real.sin e|))*(t-(1-|Real.sin e|)) := by
  dsimp only
  linear_combination -(t-1)*obstruction hp e h + (t-1)*sq_abs (Real.sin e)

end TriOctagon.Tilt
