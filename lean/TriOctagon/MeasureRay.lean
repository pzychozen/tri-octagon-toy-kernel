module

public import TriOctagon.Product
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Fixed-data equal-radius lens fibres, Measurement M20–M25 -/

@[expose] public section
noncomputable section
namespace TriOctagon.MeasureRay
open scoped Real

def area (θ : ℝ) := (2*θ - Real.sin (2*θ))/π
def gain (q : ℝ) := Real.sqrt (area (Real.arccos (q/2)))

def Valid (r d : ℝ) := 0 < r ∧ 0 ≤ d ∧ d ≤ 2*r

/-- The vector v includes all fixed transfer data of the chosen extraction. -/
def initial (v : Product.C3) (r d : ℝ) := (gain (d/r) : ℂ) • v

theorem derivative (x : ℝ) : HasDerivAt area (4*(Real.sin x)^2/π) x := by
  have h := (hasDerivAt_id' x).const_mul (2:ℝ)
  have e := (h.sub h.sin).div_const π
  rw [Real.cos_two_mul',mul_one,show (2 - (Real.cos x ^ 2 - Real.sin x ^ 2)*2) =
    4*(Real.sin x)^2 by linarith [Real.sin_sq_add_cos_sq x]] at e
  exact e

theorem area_strict : StrictMonoOn area (Set.Icc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (show Continuous area by unfold area; fun_prop).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(derivative x).deriv]
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos])
    positivity

theorem endpoints : gain 0 = 1 ∧ gain 2 = 0 := by
  have hp := Real.pi_ne_zero
  norm_num [gain,area]
  rw [show 2*(π/2) = π by ring,Real.sin_pi,sub_zero,div_self hp]

private theorem angular_chart {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 2) :
    Real.arccos (q/2) ∈ Set.Icc 0 (π/2) :=
  ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (by linarith [hq.1])⟩

theorem gain_strict : StrictAntiOn gain (Set.Icc 0 2) := by
  intro x hx y hy hxy
  have ha := angular_chart hy
  have hb := angular_chart hx
  have hz : 0 ≤ area (Real.arccos (y/2)) := by
    have h := area_strict.monotoneOn (show (0:ℝ) ∈ Set.Icc 0 (π/2) from
      ⟨le_rfl,by positivity⟩) ha ha.1
    simpa [area] using h
  apply Real.sqrt_lt_sqrt hz
  apply area_strict ha hb
  exact Real.arccos_lt_arccos (by linarith [hx.1]) (by linarith) (by linarith [hy.2])

theorem ratio_valid {r d : ℝ} (h : Valid r d) : d/r ∈ Set.Icc (0:ℝ) 2 :=
  ⟨div_nonneg h.2.1 h.1.le,(div_le_iff₀ h.1).mpr h.2.2⟩

theorem equal_ratio {v : Product.C3} (hv : v ≠ 0) {r d s e : ℝ}
    (hr : Valid r d) (hs : Valid s e) :
    initial v r d = initial v s e ↔ d/r = e/s := by
  constructor
  · intro h
    have hn : ∃ i, v i ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    obtain ⟨i,hi⟩ := hn
    have he := congrFun h i
    change (gain (d/r) : ℂ)*v i = (gain (e/s) : ℂ)*v i at he
    exact gain_strict.injOn (ratio_valid hr) (ratio_valid hs)
      (Complex.ofReal_injective (mul_right_cancel₀ hi he))
  · intro h
    rw [initial,initial,h]

theorem fixed_fibres {v : Product.C3} (hv : v ≠ 0) {r d s e : ℝ}
    (hr : Valid r d) (hs : Valid s e) :
    initial v r d = initial v s e ↔
      ∃ α : ℝ, 0 < α ∧ s = α*r ∧ e = α*d := by
  rw [equal_ratio hv hr hs,div_eq_div_iff hr.1.ne' hs.1.ne']
  constructor
  · intro h
    refine ⟨s/r,div_pos hs.1 hr.1, (div_mul_cancel₀ _ hr.1.ne').symm, ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hr.1.ne']
    exact h.symm.trans (mul_comm _ _)
  · rintro ⟨α,_,hs',he⟩
    rw [hs',he]
    ring

theorem attainable (v w : Product.C3) :
    (∃ r d, Valid r d ∧ initial v r d = w) ↔
      ∃ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 ∧ (t : ℂ) • v = w := by
  constructor
  · rintro ⟨r,d,hr,rfl⟩
    have h := ratio_valid hr
    refine ⟨gain (d/r),⟨Real.sqrt_nonneg _,?_⟩,rfl⟩
    rw [← endpoints.1]
    exact gain_strict.antitoneOn (by norm_num) h h.1
  · rintro ⟨t,ht,rfl⟩
    have hc : Continuous gain := by unfold gain area; fun_prop
    obtain ⟨q,hq,he⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 2) hc.continuousOn
      (show t ∈ Set.Icc (gain 2) (gain 0) by rw [endpoints.1,endpoints.2]; exact ht)
    refine ⟨1,q,⟨by norm_num,hq.1,by simpa using hq.2⟩,?_⟩
    rw [initial,div_one,he]

end TriOctagon.MeasureRay
