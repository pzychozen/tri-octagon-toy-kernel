module

public import TriOctagon.Concentration
public import TriOctagon.Access

/-!
# RECEIVE-01. Uniform error on one complete episode

Use comparison angle as time, the shifted state in units 2√C, and its
difference from the reference in units √(2C). Thus the initial norm of
the shifted state is 1 and the two nonlinear budgets differ by √2.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.ReceivingEpisode

open Real Set MeasureTheory AngularResidual Concentration
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def primitive (u : ℝ → E) (c s : ℝ) := 1 + ∫ t in (0:ℝ)..s, c*‖u t‖^2

theorem primitive_rate {u d : ℝ → E} (c : ℝ) (hu : ∀ s, HasDerivAt u (d s) s) (s : ℝ) :
    HasDerivAt (primitive u c) (c*‖u s‖^2) s := by
  have hc : Continuous (fun s => c*‖u s‖^2) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr
      (fun s => (hu s).continuousAt)).norm.pow 2)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add 1

theorem primitive_bound {u d : ℝ → E} {c t : ℝ} (hc : 0 ≤ c) (ht : t ∈ Icc 0 (2*π))
    (hsmall : c*(2*π) < 1/25) (hu : ∀ s, HasDerivAt u (d s) s) (h₀ : ‖u 0‖ = 1)
    (hw : ∀ s ∈ Icc 0 (2*π), ⟪u s,d s⟫ ≤ ‖u s‖ * (c*‖u s‖^2)) :
    primitive u c t < 25/24 := by
  let Q := primitive u c
  have hq := primitive_rate c hu
  have hz : Q 0 = 1 := by simp [Q,primitive]
  have hp (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < Q s := by
    have h : 0 ≤ ∫ r in (0:ℝ)..s, c*‖u r‖^2 :=
      intervalIntegral.integral_nonneg hs.1 fun r _ => by positivity
    exact add_pos_of_pos_of_nonneg zero_lt_one h
  have hb (s : ℝ) (hs : s ∈ Icc 0 t) : ‖u s‖ ≤ Q s := by
    have he := Episode.compare hs.1 hu (fun s _ => hq s) (fun s _ => by positivity)
      (fun r hr => hw r ⟨hr.1,(hr.2.trans hs.2).trans ht.2⟩)
    change ‖u s‖ ≤ ‖u 0‖ + (Q s - Q 0) at he
    linarith
  have hi (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun r => (Q r)⁻¹) (-(c*‖u s‖^2)/(Q s)^2) s :=
    (hq s).inv (hp s hs).ne'
  rcases ht.1.eq_or_lt with ht₀|ht₀
  · rw [← ht₀]
    exact hz.trans_lt (by norm_num)
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun r => (Q r)⁻¹)
    (fun r => -(c*‖u r‖^2)/(Q r)^2) ht₀
    (fun r hr => (hi r hr).continuousAt.continuousWithinAt)
    (fun r hr => hi r (Ioo_subset_Icc_self hr))
  have hs' := Ioo_subset_Icc_self hs
  have hl : -c ≤ -(c*‖u s‖^2)/(Q s)^2 := by
    rw [le_div_iff₀ (pow_pos (hp s hs') 2)]
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb s hs') 2) hc]
  rw [he,hz,inv_one,sub_zero,le_div_iff₀ ht₀] at hl
  have h : 24/25 < (Q t)⁻¹ := by
    linarith [mul_le_mul_of_nonneg_left ht.2 hc]
  rw [← one_div,lt_div_iff₀ (hp _ (right_mem_Icc.mpr ht.1))] at h
  change Q t < _
  linarith

theorem uniform {u d v e : ℝ → E} {a c t : ℝ} (hc : 0 ≤ c)
    (ha : a ∈ Icc 0 (1/100)) (ht : t ∈ Icc 0 (2*π)) (hsmall : c*(2*π) < 1/25)
    (hu : ∀ s, HasDerivAt u (d s) s) (h₀ : ‖u 0‖ = 1)
    (hw : ∀ s ∈ Icc 0 (2*π), ⟪u s,d s⟫ ≤ ‖u s‖ * (c*‖u s‖^2))
    (hv : ∀ s, HasDerivAt v (e s) s) (hz : v 0 = 0)
    (hr : ∀ s ∈ Icc 0 (2*π), ⟪v s,e s⟫ ≤ ‖v s‖ * (√2*(c*‖u s‖^2) + a*|sin s|)) :
    ‖v t‖ < 1/10 := by
  have he := angle (F := fun r => √2 * primitive u c r) ht ha.1 hz hv
    (fun s _ => (primitive_rate c hu s).const_mul (√2))
    (fun s _ => by positivity) (fun s hs => hr s ⟨hs.1,hs.2.trans ht.2⟩)
  have hp := primitive_bound hc ht hsmall hu h₀ hw
  have hq : primitive u c 0 = 1 := by simp [primitive]
  have h : area t ≤ 4 := by
    unfold area
    split_ifs <;> linarith [neg_one_le_cos t,cos_le_one t]
  have hs : √2 < 10/7 := by nlinarith [sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  rw [hq] at he
  linarith [mul_le_mul_of_nonneg_left h ha.1,ha.2,
    mul_lt_mul_of_pos_left hp (show 0 < √2 by positivity)]

def nonlinear (φ : ℝ) := √((2/3)*(1-cos φ)*(18/17))
def propagation (g : ℝ) := (18/17)*√(5/6)*g
def accessAngle := √(17/18)

theorem regime {φ g : ℝ} (hφ : φ ∈ Ioc 0 (1/100)) (hg : g ∈ Ioc 0 (1/100)) :
    φ < π/12 ∧ 0 < accessAngle ∧ accessAngle < π ∧
    g^2 + 1/9 < (1/2:ℝ)^2 ∧ nonlinear φ * (2*π) < 1/25 ∧
    propagation g ∈ Icc 0 (1/100) := by
  have hh : nonlinear φ ≤ 3/500 := by
    apply sqrt_le_iff.mpr
    constructor
    · norm_num
    nlinarith [one_sub_sq_div_two_le_cos (x := φ),hφ.1,hφ.2]
  have hh' : (18/17)*√(5/6) < 1 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5/6)]
  have ha : accessAngle < 1 := by
    unfold accessAngle
    rw [sqrt_lt' (by norm_num)]
    norm_num
  have hp := hg.1
  refine ⟨by linarith [hφ.2,pi_gt_three],by unfold accessAngle; positivity,
    by linarith [pi_gt_three],by nlinarith [hg.2],?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 2*π by positivity),pi_lt_d2]
  exact ⟨by unfold propagation; positivity, (mul_le_mul_of_nonneg_right hh'.le hp.le).trans
    (by simpa using hg.2)⟩

def X (x n r s : ℝ) := x*(r^2+n^2*cos s)
def P (x n s : ℝ) := x*n*sin s
def Z (x n r s : ℝ) := x*n*r*(1-cos s)

theorem oscillator (x n r s : ℝ) (hn : n^2 + r^2 = 1) :
    HasDerivAt (X x n r) (-n*P x n s) s ∧
    HasDerivAt (P x n) (n*X x n r s - r*Z x n r s) s ∧
    HasDerivAt (Z x n r) (r*P x n s) s := by
  refine ⟨?_,?_,?_⟩
  · convert (((hasDerivAt_cos s).const_mul (n^2)).const_add (r^2)).const_mul x using 1
    · rfl
    unfold P
    ring
  · convert (hasDerivAt_sin s).const_mul (x*n) using 1
    · rfl
    unfold X Z
    linear_combination x*n*cos s*hn
  · convert ((hasDerivAt_cos s).const_sub 1).const_mul (x*n*r) using 1
    · rfl
    unfold P
    ring

def nRate := √(15/17)
def rRate := √(2/17)

theorem reference {φ : ℝ} (hφ : φ ∈ Ioc 0 (1/100)) :
    nRate^2+rRate^2 = 1 ∧
    3/5 < |Z (-cos (φ/2)) nRate rRate π| := by
  have hc : 24/25 < cos (φ/2) := by
    nlinarith [one_sub_sq_div_two_le_cos (x := φ/2),hφ.1,hφ.2]
  have hn : nRate^2 = 15/17 := sq_sqrt (by norm_num)
  have hr : rRate^2 = 2/17 := sq_sqrt (by norm_num)
  have hu : 5/8 < 2*nRate*rRate := by
    have he : (2*nRate*rRate)^2 = 120/289 := by
      rw [mul_pow,mul_pow,hn,hr]
      norm_num
    nlinarith [show 0 ≤ 2*nRate*rRate by unfold nRate rRate; positivity]
  refine ⟨by linarith,?_⟩
  rw [Z,cos_pi]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  linarith [mul_lt_mul_of_pos_right hu (show 0 < cos (φ/2) by linarith)]

structure Model (A : Account E) (φ g : ℝ) where
  phase : φ ∈ Ioc 0 (1/100)
  speed : g ∈ Ioc 0 (1/100)
  ref : ℝ → E
  d : ℝ → E
  e : ℝ → E
  initial : A.U 0 = ref 0
  size : ‖(√2)⁻¹ • A.U 0‖ = 1
  strong : ∀ s, HasDerivAt (fun t => (√2)⁻¹ • A.U t) (d s) s
  difference : ∀ s, HasDerivAt (fun t => A.U t - ref t) (e s) s
  work : ∀ s ∈ Icc 0 (2*π),
    let u := (√2)⁻¹ • A.U s
    ⟪u,d s⟫ ≤ ‖u‖ * (nonlinear φ*‖u‖^2)
  residual : ∀ s ∈ Icc 0 (2*π),
    let u := (√2)⁻¹ • A.U s
    let v := A.U s - ref s
    ⟪v,e s⟫ ≤ ‖v‖ * (√2*(nonlinear φ*‖u‖^2) + propagation g*|sin s|)
  port : ∀ s, A.C.read (ref s) = |P (-cos (φ/2)) nRate s|
  store : ∀ s, A.R.read (ref s) = |Z (-cos (φ/2)) nRate rRate s|

variable {A : Account E} {φ g : ℝ}

theorem error (m : Model A φ g) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) :
    ‖A.U t - m.ref t‖ < 1/10 := by
  obtain ⟨_,_,_,_,hθ,ha⟩ := regime m.phase m.speed
  exact uniform (sqrt_nonneg _) ha ht hθ m.strong m.size m.work m.difference
    (sub_eq_zero.mpr m.initial) m.residual

theorem receiving (m : Model A φ g) :
    A.scale/4 < receiver A π ∧ carrier A π < A.scale/100 ∧ out A (2*π) < A.scale/100 := by
  have he := error m (show π ∈ Icc 0 (2*π) from ⟨pi_pos.le,by linarith [pi_pos]⟩)
  have hf := error m (right_mem_Icc.mpr (by positivity))
  have hc := (projected A.C (le_refl ‖A.U π - m.ref π‖)).2
  have hr := (projected A.R he.le).1
  have ho := (projected A.O (le_refl ‖A.U (2*π) - m.ref (2*π)‖)).2
  have hz : A.O.read (m.ref (2*π)) = 0 := by
    have h := A.split (m.ref (2*π))
    simp [m.port,m.store,P,Z] at h
    exact h
  simp [m.port,P] at hc
  rw [m.store] at hr
  rw [hz,zero_add] at ho
  have h₁ : 1/4 < A.R.read (A.U π)^2 := by nlinarith [(reference m.phase).2]
  have h₂ : A.C.read (A.U π)^2 < 1/100 := by nlinarith [A.C.nonneg (A.U π)]
  have h₃ : A.O.read (A.U (2*π))^2 < 1/100 := by nlinarith [A.O.nonneg (A.U (2*π))]
  refine ⟨?_,?_,?_⟩
  · unfold receiver
    linarith [mul_lt_mul_of_pos_left h₁ A.pos]
  · unfold carrier
    linarith [mul_lt_mul_of_pos_left h₂ A.pos]
  unfold out
  linarith [mul_lt_mul_of_pos_left h₃ A.pos]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem recovery (m : Model A φ g) (w : Access.Window H)
    (link : ∀ s, out A (s*accessAngle) =
      (5/12)*(1+cos φ)*A.scale*‖w.U s‖^2) :
    let F := 2*π
    let T := accessAngle
    1053/4096*A.scale < out A T ∧
    0 < T ∧ T < π ∧ π < F ∧
    A.scale/4 < receiver A π ∧ carrier A π < A.scale/100 ∧ out A F < A.scale/100 ∧
    receiver A π / out A π ∈ Ioc (25/26) 1 ∧
    receiver A F / receiver A π ∈ Ico 0 (1/25) ∧
    (A.H F - A.H T) / out A T ∈ Ioc (24/25) 1 ∧
    (A.H F - A.H π) / out A π ∈ Ioc (24/25) 1 ∧
    6/25*A.scale < A.H F - A.H π := by
  obtain ⟨hφ,h₁,h₂,_⟩ := regime m.phase m.speed
  have ha := A.pos
  have hcos := (Episode.cos_bound m.phase.1 hφ).1
  have hl : 1053/4096*A.scale < out A accessAngle := by
    have hs := link 1
    rw [one_mul] at hs
    have h : (9/16:ℝ)^2 < ‖w.U 1‖^2 := by nlinarith [Access.amplitude w]
    have hh := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left h (show 0 < 5/12*(1+cos φ) by linarith)) ha
    linarith [mul_lt_mul_of_pos_right hcos ha]
  obtain ⟨hr,hc,hf⟩ := receiving m
  have h₀ : 0 ≤ out A (2*π) := mul_nonneg ha.le (sq_nonneg _)
  have h₃ : 0 ≤ carrier A π := mul_nonneg ha.le (sq_nonneg _)
  have h₄ : 0 < receiver A π := by linarith
  have h₅ : A.scale/4 < out A π := by rw [decomposition]; linarith
  have h₆ : 0 < out A π := by linarith
  have h₇ : receiver A (2*π) ≤ out A (2*π) := by
    rw [decomposition]
    exact le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))
  have h (t : ℝ) (ht : A.scale/4 < out A t) :
      (A.H (2*π)-A.H t)/out A t ∈ Ioc (24/25) 1 := by
    have hp : 0 < out A t := by linarith
    rw [net,mem_Ioc,lt_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
  refine ⟨hl,h₁,h₂,by linarith [pi_pos],hr,hc,hf,?_,?_,h _ (by linarith),h _ h₅,?_⟩
  · rw [mem_Ioc,lt_div_iff₀ h₆,div_le_iff₀ h₆,decomposition]
    constructor <;> linarith
  · refine ⟨div_nonneg (mul_nonneg ha.le (sq_nonneg _)) h₄.le,?_⟩
    rw [div_lt_iff₀ h₄]
    linarith
  rw [net]
  linarith

end TriOctagon.ReceivingEpisode
