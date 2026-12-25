module

public import TriOctagon.D1Correspondence

/-! RD §§7–8 applied to the selected states and a simultaneous estimate
for the two small parameters in D38. -/
@[expose] public section
noncomputable section
namespace TriOctagon.D1
open ResponseDrift Filter Topology Asymptotics
open scoped Real

variable {δ ρ : ℝ} {r : Vec → Vec} {y : Param → Unknown}

theorem distinct_local (hf : Family δ ρ r y) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x : P, ‖x‖ < d → A x ≠ 0 → ∀ h ∈ rangeH,
      0 < SC h (r x) ∧ rate y h x ≠ 0 ∧ normalized h (r x) ≠ 0 := by
  obtain ⟨d,hd,hδ,hu⟩ := sign_comparison hf (positive_quotient hf (fun _ hh => actual_limit hf hh))
  refine ⟨d,hd,hδ,?_⟩
  intro x hx hn h hh
  obtain ⟨_,_,_,hc,_,_,_,hz,_⟩ := hu x hx h hh
  have hc' : 0 < SC h (r x) := hc
  have hp : normalized h (r x) ≠ 0 := by
    rw [response_factor (hf.aligned x.val (hx.trans_le hδ)).1 h]
    exact mul_ne_zero hn hc'.ne'
  exact ⟨hc',mt hz.mp hp,hp⟩

theorem actual_orders (hf : Family δ ρ r y) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x : P, ‖x‖ < d → A x ≠ 0 →
      normalized 0 (r x) ≠ 0 ∧ rate y 0 x ≠ 0 ∧
      ((fun h => raw h (r x) - h^3*normalized 0 (r x)) =O[𝓝 0] (fun h : ℝ => h^4)) ∧
      ((fun h => rate y h x - rate y 0 x) =O[𝓝 0] (fun h : ℝ => h)) ∧
      ((fun h => h*rate y h x - h*rate y 0 x) =O[𝓝 0] (fun h : ℝ => h^2)) := by
  obtain ⟨d,hd,hδ,hu⟩ := distinct_local hf
  refine ⟨d,hd,hδ,?_⟩
  intro x hx hn
  have hz : (0:ℝ) ∈ rangeH := by constructor <;> norm_num
  obtain ⟨_,hr,hp⟩ := hu x hx hn 0 hz
  have ha := (hf.selected _ hz x (hx.trans_le hδ)).1
  have hb : AnalyticAt ℝ (fun h => rate y h x) 0 := by
    have he := ha.comp (f := fun h => (h,x.val)) (by apply ContDiffAt.analyticAt; fun_prop)
    exact ((ContinuousLinearMap.snd ℝ Tri ℝ).analyticAt _).comp he
  have hi := hb.differentiableAt.isBigO_sub
  refine ⟨hp,hr,(scales (hf.aligned x.val (hx.trans_le hδ)).1 hb).1,?_,?_⟩
  · simpa using hi
  exact ((isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul hi).congr
    (fun h => by ring) (fun h => by ring)

theorem actual_nonselection (hf : Family δ ρ r y) :
    ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ ∀ x : P, ‖x‖ < d → A x ≠ 0 → ∀ h ∈ rangeH, 0 < h →
      let z := state (y (h,x))
      let ω := h*rate y h x
      radial (r x) ≠ z ∧ radial (r x) ≠ ResponseDrift.flip z ∧ z ≠ ResponseDrift.flip z ∧
      raw h (r x) ≠ 0 ∧ F h x (radial (r x)) = radial (r x) ∧
      relative h x z ω ∧ relative h x (ResponseDrift.flip z) (-ω) ∧
      ¬ ∃ predict : ℝ → ℝ, predict (raw h (r x)) = 0 ∧ predict (raw h (r x)) = ω := by
  obtain ⟨d,hd,hδ,hu⟩ := distinct_local hf
  refine ⟨d,hd,hδ,?_⟩
  intro x hx hn h hh hp
  obtain ⟨_,hν,hc⟩ := hu x hx hn h hh
  have ha := (hf.aligned x (hx.trans_le hδ)).1
  have hw := mul_ne_zero hp.ne' hν
  obtain ⟨hF,he,_,hb,_,_,hs,_⟩ := witnesses hf hh (x := x) (hx.trans_le hδ)
  obtain ⟨h₁,h₂,h₃⟩ := distinct_states hp ha (hs 0).1 he hw hb
  refine ⟨h₁,h₂,h₃,?_,hF,he,conjugate_rate he,?_⟩
  · rw [raw_normalized ha]; exact mul_ne_zero (pow_ne_zero _ hp.ne') hc
  · rintro ⟨f,hf,hg⟩
    exact hw (hg.symm.trans hf)

def coefficientTail (h : ℝ) := √3*(35025-142128*h+160704*h^2)/(6*(1-3*h)^3)

theorem step_coefficient {h : ℝ} (hh : h ∈ rangeH) :
    cD h = 344*√3/3 + 992*√3*h + h^2*coefficientTail h := by
  have hd : 1-3*h ≠ 0 := by linarith [hh.2]
  unfold cD coefficientTail
  rw [← sub_eq_iff_eq_add,← mul_div_assoc,← sub_div,div_eq_iff (by positivity)]
  ring

theorem ray_small (t : ℝ) : ‖ray t‖ ≤ |t| := by
  rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  unfold ray
  split_ifs <;> simp

theorem two_parameters (hf : Family δ ρ r y) :
    ∃ d K L : ℝ, 0 < d ∧ d ≤ δ ∧ 0 < K ∧ 0 < L ∧ ∀ h ∈ rangeH, ∀ t : ℝ, |t| < d →
      |h*N y h t - (688*√3/3*h*t^3+1984*√3*h^2*t^3)| ≤
        K*h*|t|^5 + L*h^3*|t|^3 := by
  obtain ⟨d,K,hd,hδ,hK,hu⟩ := uniform_drift hf
  have hc : ContinuousOn coefficientTail rangeH := by
    intro h hh
    have hn : 1-3*h ≠ 0 := by linarith [hh.2]
    apply ContinuousAt.continuousWithinAt
    unfold coefficientTail
    fun_prop (disch := positivity)
  obtain ⟨L,hL⟩ := (show IsCompact rangeH from isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨d,8*K,2*(|L|+1),hd,hδ,by positivity,by positivity,?_⟩
  intro h hh t ht
  have hp : 0 ≤ h := hh.1
  have he := (hu h hh _ ((ray_small t).trans_lt ht) (ray_factor t).1).2
  have hb : |coefficientTail h| ≤ |L|+1 := by
    rw [← Real.norm_eq_abs]
    exact (hL h hh).trans ((le_abs_self L).trans (by linarith))
  have hx : h*N y h t - (688*√3/3*h*t^3+1984*√3*h^2*t^3) =
      h*(rate y h (ray t) - cD h*A (ray t)) + (2*coefficientTail h)*h^3*t^3 := by
    rw [N,(ray_factor t).2,step_coefficient hh]; ring
  rw [hx]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg hp,mul_comm (8*K) h,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ray_small t) _) (by positivity))
  · rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hp,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr

end TriOctagon.D1
