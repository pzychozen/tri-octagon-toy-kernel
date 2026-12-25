module

public import TriOctagon.ExchangeFrame
public import TriOctagon.ReceivingEpisode

/-! Registered chiral launch, arbitrary yaw and its actual derivative. -/
@[expose] public section
noncomputable section
namespace TriOctagon.LaunchLaw
open PeriodicExchange Real

def a (x : Six) := √((x 0)^2+(x 1)^2+(x 2)^2)
def b (x : Six) := √((x 3)^2+(x 4)^2+(x 5)^2)
def X (x y : Six) := x 1*y 5-x 2*y 4
def Y (x y : Six) := x 2*y 3-x 0*y 5
def Z (x y : Six) := x 0*y 4-x 1*y 3

theorem split (x : Six) : ‖x‖^2 = a x^2 + b x^2 := by
  rw [EuclideanSpace.norm_sq_eq,a,b,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp [Fin.sum_univ_succ,Real.norm_eq_abs]
  ring

theorem lagrange (x y : Six) :
    X x y^2 + Y x y^2 + Z x y^2 + (x 0*y 3+x 1*y 4+x 2*y 5)^2 =
      a x^2*b y^2 := by
  rw [a,b,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  unfold X Y Z
  ring

theorem components (κ scale δ : ℝ) (x y : Six) :
    let r := κ*scale/√7
    let u := 2*r*(sin δ*X x y + cos δ*Y x y)
    let v := r*√3*Z x y
    (registration κ scale δ x y).fst = u+v ∧
    (registration κ scale δ x y).snd = u-v := by
  have c (u v w : Two) :
      chiral u v w x y = X x y • u + Y x y • v + Z x y • w := rfl
  dsimp only [registration]
  rw [c]
  simp only [WithLp.add_fst,WithLp.smul_fst,WithLp.add_snd,WithLp.smul_snd,smul_eq_mul]
  simp only [
    show ∀ a b : ℝ, (WithLp.toLp 2 (a,b) : Two).fst = a from fun _ _ => rfl,
    show ∀ a b : ℝ, (WithLp.toLp 2 (a,b) : Two).snd = b from fun _ _ => rfl]
  constructor <;> ring

theorem norm_reg (κ scale δ : ℝ) (x y : Six) :
    ‖registration κ scale δ x y‖^2 =
      (κ*scale)^2/7*(8*(sin δ*X x y + cos δ*Y x y)^2 + 6*Z x y^2) := by
  obtain ⟨h,k⟩ := components κ scale δ x y
  rw [WithLp.prod_norm_sq_eq_of_L2,h,k,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  generalize sin δ*X x y + cos δ*Y x y = w
  ring_nf
  simp [sq_sqrt]
  ring

def gain (κ scale : ℝ) := |κ*scale| * √(8/7)

theorem port_bound (κ scale δ : ℝ) (x y : Six) :
    ‖registration κ scale δ x y‖ ≤ gain κ scale * (a x*b y) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by unfold gain a b; positivity)).mp
  rw [norm_reg,gain,mul_pow (|κ*scale| * √(8/7)),mul_pow |κ*scale|,
    mul_pow (a x),sq_abs,sq_sqrt (by norm_num)]
  have h : (sin δ*X x y + cos δ*Y x y)^2 ≤ X x y^2+Y x y^2 := by
    have e : (sin δ*X x y + cos δ*Y x y)^2 + (cos δ*X x y - sin δ*Y x y)^2 =
        X x y^2+Y x y^2 := by
      linear_combination (X x y^2+Y x y^2)*(sin_sq_add_cos_sq δ)
    linarith [sq_nonneg (cos δ*X x y - sin δ*Y x y)]
  have t : 8*(sin δ*X x y + cos δ*Y x y)^2 + 6*Z x y^2 ≤ 8*(a x^2*b y^2) := by
    rw [← lagrange]
    linarith [sq_nonneg (Z x y),sq_nonneg (x 0*y 3+x 1*y 4+x 2*y 5)]
  convert mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (κ*scale)^2/7) using 1
  ring

theorem derivative (κ scale δ : ℝ) (x : Six) :
    ‖jac (registration κ scale δ) x‖ ≤ gain κ scale * ‖x‖ := by
  have hg : 0 ≤ gain κ scale := by unfold gain; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h : a x*b y + a y*b x ≤ ‖x‖ * ‖y‖ := by
    apply (sq_le_sq₀ (by unfold a b; positivity) (by positivity)).mp
    rw [mul_pow,split,split]
    nlinarith [sq_nonneg (a x*a y - b x*b y)]
  refine le_trans (norm_add_le (registration κ scale δ x y) (registration κ scale δ y x)) ?_
  refine (add_le_add (port_bound κ scale δ x y) (port_bound κ scale δ y x)).trans ?_
  rw [← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hg

def coherent (φ : ℝ) : Six := WithLp.toLp 2 ![1, cos φ, 1, 0, sin φ, 0]

theorem radius (φ : ℝ) : ‖coherent φ‖^2 = 3 := by
  rw [split,a,b,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  simp [coherent]
  linarith [sin_sq_add_cos_sq φ]

theorem power (κ scale φ : ℝ) :
    ‖registration κ scale (π/4) (coherent φ) (coherent φ)‖^2 =
      10*(κ*scale)^2*sin φ^2/7 := by
  rw [norm_reg]
  simp [X,Y,Z,coherent,sin_pi_div_four,cos_pi_div_four]
  ring_nf
  norm_num
  ring

theorem size (κ scale δ : ℝ) (x : Six) :
    ‖registration κ scale δ x x‖ ≤ gain κ scale * ‖x‖^2 / 2 := by
  refine (port_bound κ scale δ x x).trans ?_
  rw [split]
  have h : 0 ≤ gain κ scale := by unfold gain; positivity
  nlinarith [mul_nonneg h (sq_nonneg (a x - b x))]

theorem variation (κ scale δ : ℝ) (x y : Six) :
    ‖registration κ scale δ x x - registration κ scale δ y y‖ ≤
      gain κ scale * ((‖x‖+‖y‖)/2) * ‖x-y‖ := by
  let D := registration κ scale δ
  have h : jac D ((1/2:ℝ) • (x+y)) (x-y) = D x x - D y y := by
    simp only [jac,add_apply,ContinuousLinearMap.flip_apply,
      map_smul,map_add,map_sub,smul_apply]
    module
  rw [← h]
  refine ((jac D _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((derivative κ scale δ _).trans ?_) (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by unfold gain; positivity)
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num)]
  linarith [norm_add_le x y]

/-- Bound on the actual drive derivative J x' with the reciprocal law
x' = -η/(2α) J* y. No residual hypothesis for this term. -/
theorem feedback_rate (κ scale δ : ℝ) (x : Six) (y : Two)
    {η α R : ℝ} (hη : 0 ≤ η) (hα : 0 < α) (hR : ‖x‖ ≤ R) :
    let J := jac (registration κ scale δ) x
    ‖J ((-(η/(2*α))) • J.adjoint y)‖ ≤
      η/(2*α) * (gain κ scale)^2 * R^2 * ‖y‖ := by
  intro J
  have h := (derivative κ scale δ x).trans
    (mul_le_mul_of_nonneg_left hR (show 0 ≤ gain κ scale by unfold gain; positivity))
  refine (J.le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (by positivity)]
  have ha := J.adjoint.le_opNorm y
  rw [ContinuousLinearMap.adjoint.norm_map] at ha
  have hj : ‖J‖ ≤ gain κ scale * R := h
  calc
    _ ≤ (gain κ scale * R) * (η/(2*α) * (gain κ scale * R * ‖y‖)) :=
      mul_le_mul hj (mul_le_mul_of_nonneg_left
        (ha.trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))) (by positivity))
        (by positivity) ((norm_nonneg J).trans hj)
    _ = _ := by ring

theorem forcing (κ scale φ η : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    (η*√m*‖registration κ scale (π/4) (coherent φ) (coherent φ)‖)^2 =
      η^2*m*(10*(κ*scale)^2*sin φ^2/7) := by
  rw [mul_pow,mul_pow,sq_sqrt hm,power]

end TriOctagon.LaunchLaw
