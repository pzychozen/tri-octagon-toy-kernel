module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Equal-circle lens geometry, §§4–5. -/
@[expose] public section
noncomputable section
namespace TriOctagon.CircleLens
open scoped Real Topology
open Filter

def shape (t : ℝ) := 2*t-Real.sin (2*t)
def perimeter (r t : ℝ) := 4*r*t
def area (r t : ℝ) := r^2*shape t
def separation (r t : ℝ) := 2*r*Real.cos t
def J (t : ℝ) := shape t/(16*t^2)
def h (t : ℝ) := Real.sin t - t*Real.cos t
def slope (t : ℝ) := Real.cos t*h t/(4*t^3)
def condition (t : ℝ) := J t/(t*slope t)

theorem h_derivative (t : ℝ) : HasDerivAt h (t*Real.sin t) t := by
  convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
  · rfl
  ring

theorem h_positive {t : ℝ} (ht : 0 < t) (hu : t ≤ π/2) : 0 < h t := by
  have hm : StrictMonoOn h (Set.Icc 0 (π/2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro x _
      exact (h_derivative x).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(h_derivative _).deriv]
      exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos]))
  simpa [show h 0 = 0 by simp [h]] using hm ⟨le_rfl,ht.le.trans hu⟩ ⟨ht.le,hu⟩ ht

theorem shape_derivative (t : ℝ) : HasDerivAt shape (4*Real.sin t^2) t := by
  have hx := (hasDerivAt_id' t).const_mul 2
  convert hx.sub hx.sin using 1
  · rfl
  rw [Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem J_derivative {t : ℝ} (ht : 0 < t) : HasDerivAt J (slope t) t := by
  have hx := ((hasDerivAt_id' t).pow 2).const_mul 16
  convert (shape_derivative t).div hx (by change 16*t^2 ≠ 0; positivity) using 1
  · rfl
  norm_num [slope,h,shape,Real.sin_two_mul]
  field_simp
  linear_combination -16*t * (Real.sin_sq_add_cos_sq t)

theorem J_increasing : StrictMonoOn J (Set.Ioc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · intro x hx
    exact (J_derivative hx.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro x hx
    rw [(J_derivative hx.1).deriv,slope]
    have hp := hx.1
    exact div_pos (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hx.2⟩)
      (h_positive hx.1 hx.2.le)) (by positivity)

theorem quotient {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    area r t / perimeter r t^2 = J t := by
  unfold area perimeter J
  field_simp
  ring

theorem recovery {r t : ℝ} (ht : 0 < t) : perimeter r t / (4*t) = r := by
  unfold perimeter
  field_simp

theorem joint_inverse {r s t u : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : t ∈ Set.Ioc 0 (π/2)) (hu : u ∈ Set.Ioc 0 (π/2))
    (hp : perimeter r t = perimeter s u) (ha : area r t = area s u) :
    t = u ∧ r = s ∧ separation r t = separation s u := by
  have he : J t = J u := by rw [← quotient hr ht.1,← quotient hs hu.1,hp,ha]
  obtain rfl := J_increasing.injOn ht hu he
  have h : r = s := by rw [← recovery (r:=r) ht.1,hp,recovery ht.1]
  exact ⟨rfl,h,by rw [h]⟩

/-- Complex coordinates on the plane. The rigid placement matches both
centres in the supplied order, including the coincident-centre case. -/
theorem rigid_placement (a b c d : ℂ) (h : ‖b-a‖ = ‖d-c‖) :
    ∃ f : ℂ → ℂ, Function.Bijective f ∧ (∀ x y, ‖f x-f y‖ = ‖x-y‖) ∧
      f a = c ∧ f b = d := by
  have he : ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ*(b-a) = d-c := by
    by_cases hn : b-a = 0
    · rw [hn,norm_zero,eq_comm,norm_eq_zero] at h
      exact ⟨1,norm_one,by rw [hn,h,mul_zero]⟩
    exact ⟨(d-c)/(b-a),by rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr hn)],
      div_mul_cancel₀ _ hn⟩
  obtain ⟨μ,hμ,hm⟩ := he
  have hn : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hμ]; norm_num)
  refine ⟨fun x => c+μ*(x-a),⟨?_,?_⟩,?_,by simp,by dsimp only; rw [hm]; ring⟩
  · intro x y hxy
    exact sub_left_inj.mp (mul_left_cancel₀ hn (add_left_cancel hxy))
  · intro y
    exact ⟨(y-c)/μ + a,by dsimp only; rw [add_sub_cancel_right,mul_div_cancel₀ _ hn]; ring⟩
  · intro x y
    dsimp only
    rw [show c+μ*(x-a)-(c+μ*(y-a)) = μ*(x-y) by ring,norm_mul,hμ,one_mul]

theorem tangent_data (r : ℝ) : perimeter r 0 = 0 ∧ area r 0 = 0 ∧ separation r 0 = 2*r := by
  simp [perimeter,area,shape,separation]

theorem coincident_data (r : ℝ) : separation r (π/2) = 0 ∧ J (π/2) = 1/(4*π) ∧
    deriv J (π/2) = 0 := by
  rw [(J_derivative (show 0 < π/2 by positivity)).deriv]
  simp [separation,J,shape,slope]
  field_simp
  rw [Real.sin_pi]
  ring

theorem sin_ratio :
    Tendsto (fun t => Real.sin t / t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  refine HasDerivAt.lhopital_zero_right_on_Ico (f:=Real.sin) (g:=fun x=>x)
    (f':=Real.cos) (g':=fun _ => 1)
    (show (0:ℝ)<1 by norm_num) (fun x _ => Real.hasDerivAt_sin _) (fun _ _ => hasDerivAt_id' _)
    Real.continuous_sin.continuousOn continuous_id.continuousOn
    (fun _ _=>one_ne_zero) Real.sin_zero rfl ?_
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
    (Real.continuous_cos.tendsto 0)

theorem shape_h :
    Tendsto (fun t => shape t / h t) (𝓝[>] (0:ℝ)) (𝓝 4) := by
  refine HasDerivAt.lhopital_zero_right_on_Ico (f:=shape) (g:=h)
    (f':=fun x=>4*Real.sin x^2) (g':=fun x=>x*Real.sin x)
    Real.pi_pos (fun x _ => shape_derivative x) (fun x _ => h_derivative x)
    (show Continuous shape by unfold shape; fun_prop).continuousOn
    (show Continuous h by unfold h; fun_prop).continuousOn
    (fun x hx => mul_ne_zero hx.1.ne' (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne')
    (by simp [shape]) (by simp [h]) ?_
  have he : Tendsto (fun t => 4*(Real.sin t/t)) (𝓝[>] (0:ℝ)) (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul sin_ratio
  apply he.congr'
  filter_upwards with t
  by_cases hs : Real.sin t = 0
  · simp [hs]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

theorem condition_eq (t : ℝ) : condition t = shape t / h t / (4*Real.cos t) := by
  unfold condition J slope
  by_cases ht : t = 0
  · simp [ht,h]
  by_cases hs : Real.cos t = 0
  · simp [hs]
  by_cases hh : h t = 0
  · simp [hh]
  field_simp
  ring

theorem tangent_condition : Tendsto condition (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hc := tendsto_nhdsWithin_of_tendsto_nhds (s:=Set.Ioi (0:ℝ))
    (Real.continuous_cos.tendsto 0)
  rw [show condition = (fun t => shape t / h t)/(fun t => 4*Real.cos t)
      from funext condition_eq]
  simpa using shape_h.div ((tendsto_const_nhds (x:=(4:ℝ))).mul hc) (by simp)

theorem coincidence_condition :
    Tendsto (fun ε => ε * condition (π/2-ε)) (𝓝[>] (0:ℝ)) (𝓝 (π/4)) := by
  have hf : Tendsto (fun ε => shape (π/2-ε)) (𝓝[>] (0:ℝ)) (𝓝 π) := by
    have hc : Continuous (fun ε => shape (π/2-ε)) := by unfold shape; fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [shape, show 2 * (π / 2) = π by ring, Real.sin_pi] using hc.tendsto 0
  have hg : Tendsto (fun ε => h (π/2-ε)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hc : Continuous (fun ε => h (π/2-ε)) := by unfold h; fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa [h] using hc.tendsto 0
  have he : Tendsto (fun t => 4*(Real.sin t/t)) (𝓝[>] (0:ℝ)) (𝓝 4) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul sin_ratio
  have hl := (hf.div hg one_ne_zero).div he (by norm_num)
  rw [div_one] at hl
  apply hl.congr'
  filter_upwards with t
  rw [condition_eq,Real.cos_pi_div_two_sub]
  simp only [Pi.div_apply]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- Determinant with data ordered as (perimeter, area) and inputs (radius, half-angle). -/
def jacobian (r t : ℝ) :=
  deriv (fun s => perimeter s t) r * deriv (area r) t -
    deriv (perimeter r) t * deriv (fun s => area s t) r

theorem jacobian_identity (r t : ℝ) :
    jacobian r t = 16*r^2*Real.cos t*h t := by
  have hp := (((hasDerivAt_id' r).const_mul 4).mul_const t).deriv
  have ha := ((shape_derivative t).const_mul (r^2)).deriv
  have ht := ((hasDerivAt_id' t).const_mul (4*r)).deriv
  have hr := (((hasDerivAt_id' r).pow 2).mul_const (shape t)).deriv
  change deriv (fun s => s^2*shape t) r = _ at hr
  unfold jacobian perimeter area
  rw [hp,ha,ht,hr]
  norm_num [shape,h,Real.sin_two_mul]
  linear_combination 16*r^2*t * (Real.sin_sq_add_cos_sq t)

theorem jacobian_positive {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hu : t < π/2) :
    0 < jacobian r t := by
  rw [jacobian_identity]
  have hc := Real.cos_pos_of_mem_Ioo (x:=t) ⟨by linarith [Real.pi_pos],hu⟩
  have hh := h_positive ht hu.le
  positivity

theorem endpoint_jacobians (r : ℝ) :
    jacobian r 0 = 0 ∧ jacobian r (π/2) = 0 := by
  simp [jacobian_identity,h]

end TriOctagon.CircleLens
