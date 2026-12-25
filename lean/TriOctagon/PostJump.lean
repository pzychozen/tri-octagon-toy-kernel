module

public import TriOctagon.Arc
public import TriOctagon.Readouts
public import TriOctagon.Launch
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Cadence F07 at the fixed native coefficients. The argument uses the actual
simultaneous prestage and the actual harmonic-three update. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Route
open Native Symmetry Bearings Readouts
open scoped Real ComplexConjugate

def entrance (φ : ℝ) : Tri := fun i => if i = 1 then rotor φ else 1

private theorem width {φ : ℝ} (hu : φ ≤ 1/100) : φ - 0 ≤ π/12 := by
  linarith [Real.pi_gt_three]

theorem entered {φ : ℝ} (hp : 0 < φ) (hu : φ ≤ 1/100) :
    Admitted (entrance φ) ∧ Arc (entrance φ) 0 φ := by
  have hn (i : ZMod 3) : ‖entrance φ i‖ = 1 := by
    unfold entrance
    split <;> simp [rotor_norm]
  have ha : Arc (entrance φ) 0 φ := by
    intro i
    by_cases hi : i = 1
    · exact ⟨φ,⟨hp.le,le_rfl⟩,by simp [Lifted,entrance,hi,rotor_norm]⟩
    · exact ⟨0,⟨le_rfl,hp.le⟩,by simp [Lifted,entrance,hi,rotor_zero]⟩
  refine ⟨⟨0,fun i => ?_⟩,ha⟩
  obtain ⟨t,⟨hl,hr⟩,ht⟩ := ha i
  exact ⟨(by norm_num : (9:ℝ)/10 ≤ 1).trans (hn i).ge,
    (hn i).le.trans (by norm_num),t,⟨hl,by linarith [width hu]⟩,ht⟩

theorem area_pre (φ : ℝ) :
    cC (stage (entrance φ)) = 284971/300000 * Real.sin φ := by
  have h₀ : stage (entrance φ) 0 =
      ((1-1/10000-1/60 : ℝ):ℂ)*1 + ((1/60 : ℝ):ℂ)*rotor φ := by
    rw [stage_eq]
    norm_num [coeff,phaseWells,entrance,show (-1:ZMod 3) ≠ 1 by decide]
    ring
  have h₁ : stage (entrance φ) 1 =
      ((2/60 : ℝ):ℂ)*1 + ((1-2/60 : ℝ):ℂ)*rotor φ := by
    rw [stage_eq]
    norm_num [coeff,phaseWells,entrance,rotor_norm,show (2:ZMod 3) ≠ 1 by decide]
    ring
  rw [cC,h₀,h₁,area_real_mix]
  simp only [area,Complex.one_re,Complex.one_im,(rotor_coord _).2]
  ring

private theorem cC_angle {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i)) :
    cC x = ‖x 0‖ * ‖x 1‖ * Real.sin (θ 1-θ 0) := by
  rw [cC,area_conj_mul,lifted_product (h 0) (h 1),Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,(rotor_coord _).2]

theorem gap_retained (θ : Wells 3) (h : θ 0 < θ 1) :
    (97/100)*(θ 1-θ 0) ≤ outputAngle θ 1-outputAngle θ 0 := by
  have h' := Real.abs_sin_sub_sin_le (3*(θ 2-θ 1)) (3*(θ 2-θ 0))
  rw [abs_of_neg (by linarith : 3*(θ 2-θ 1)-3*(θ 2-θ 0) < 0)] at h'
  change _ ≤ θ 1 + (1/300)*(Real.sin (3*(θ 0-θ 1)) + Real.sin (3*(θ 2-θ 1))) -
    (θ 0 + (1/300)*(Real.sin (3*(θ 2-θ 0)) + Real.sin (3*(θ 1-θ 0))))
  rw [← neg_sub (θ 1) (θ 0),mul_neg,Real.sin_neg]
  linarith [(abs_le.mp h').1,Real.sin_le (by linarith : 0 ≤ 3*(θ 1-θ 0))]

private theorem sin_floor {a b : ℝ} (hp : 0 < a) (hu : a ≤ π)
    (hl : 97/100*a ≤ b) (hb : b ≤ π/2) :
    97/100*Real.sin a ≤ Real.sin b := by
  have he := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 π from ⟨le_rfl,Real.pi_pos.le⟩)
    (show a ∈ Set.Icc 0 π from ⟨hp.le,hu⟩)
    (show (0:ℝ) ≤ 3/100 by norm_num) (show (0:ℝ) ≤ 97/100 by norm_num) (by norm_num)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add] at he
  exact he.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hl)

theorem area_post {φ : ℝ} (hp : 0 < φ) (hu : φ ≤ 1/100) :
    (97/100)*(284971/300000)*Real.sin φ ≤ cC (phaseStep (entrance φ)) := by
  obtain ⟨hx,ha⟩ := entered hp hu
  have hh := stage_arc hx ha (width hu)
  unfold Arc at hh
  choose θ hθ using hh
  have hi (i : ZMod 3) := (hθ i).1
  have hf (i : ZMod 3) := (hθ i).2
  have hd : θ 0 < θ 1 := by
    have he := area_pre φ
    rw [cC_angle hf] at he
    have hg := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
    by_contra! hn
    have hl := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hn)
      (by linarith [(hi 0).2,(hi 1).1,Real.pi_gt_three])
    rw [← neg_sub (θ 0) (θ 1),Real.sin_neg] at he
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg (stage (entrance φ) 0))
      (norm_nonneg (stage (entrance φ) 1))) (neg_nonpos.mpr hl)]
  have hout : outputAngle θ 1-outputAngle θ 0 ≤ π/2 := by
    have h1 : 0 ≤ totalAngle θ := by unfold totalAngle; linarith [(hi 0).1,(hi 1).1,(hi 2).1]
    have h2 : totalAngle θ ≤ 3*φ := by unfold totalAngle; linarith [(hi 0).2,(hi 1).2,(hi 2).2]
    linarith [angle_lower θ hi (width hu) 0,angle_upper θ hi (width hu) 1,
      mul_nonneg rate_pos.le h1,mul_nonneg rate_pos.le (sub_nonneg.mpr h2),Real.pi_gt_three]
  have he := sin_floor (sub_pos.mpr hd) (by linarith [(hi 1).2,(hi 0).1,Real.pi_gt_three])
    (gap_retained θ hd) hout
  have hn (i : ZMod 3) : ‖phaseStep (entrance φ) i‖ = ‖stage (entrance φ) i‖ :=
    norm_step _ _ _ _ _ _
  rw [mul_assoc,← area_pre,cC_angle hf,cC_angle (output_lift hx hf),hn,hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (norm_nonneg _))

def ports (G : ℝ) (x : Tri) : Ports := fun i =>
  G/Real.sqrt 7 * (Real.sqrt 2*(cA x + cB x) +
    (if i = 0 then Real.sqrt 3 else -Real.sqrt 3)*cC x)

theorem ports_identity (G : ℝ) (x : Tri) :
    size (ports G x) = G^2/7 * (4*(cA x+cB x)^2+6*cC x^2) := by
  norm_num [size,ports]
  have h7 : Real.sqrt 7 ^2 = 7 := Real.sq_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ^2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [h7]
  ring_nf
  rw [h2,h3]
  ring

theorem drive_lower {G φ : ℝ} (hG : 0 < G) (hp : 0 < φ) (hu : φ ≤ 1/100) :
    0 < 6*G^2/7*(97/100)^2*(284971/300000)^2*Real.sin φ^2 ∧
    6*G^2/7*(97/100)^2*(284971/300000)^2*Real.sin φ^2 ≤
      size (ports G (phaseStep (entrance φ))) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_gt_three])
  refine ⟨by positivity,?_⟩
  rw [ports_identity]
  have hb := pow_le_pow_left₀ (by positivity) (area_post hp hu) 2
  have hg : 0 ≤ G^2 := sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_left hb hg,
    mul_nonneg hg (sq_nonneg (cA (phaseStep (entrance φ))+cB (phaseStep (entrance φ))))]

theorem first_exchange (E : Launch) {G φ h : ℝ} (hG : 0 < G) (hp : 0 < φ)
    (hu : φ ≤ 1/100) (dwell : 0 < h) (hE : start E = ports G (phaseStep (entrance φ))) :
    ∃ δ > (0:ℝ), 0 < min h δ ∧
      ∀ t ∈ Set.Ioo 0 (min h δ), 0 < E.debit t ∧ 0 < storage E t := by
  obtain ⟨hl,hr⟩ := drive_lower hG hp hu
  obtain ⟨δ,hδ,hpos⟩ := positive E (by rw [hE]; exact hl.trans_le hr)
  exact ⟨δ,hδ,lt_min dwell hδ,fun t ht => hpos t ⟨ht.1,(lt_min_iff.mp ht.2).2⟩⟩

end TriOctagon.Route
