module

public import TriOctagon.Arc
public import TriOctagon.NPC

/-! Pairwise contraction of the synchronized phase gaps on the admitted arc. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Coherence Symmetry
open scoped Real ComplexConjugate

/-- The third term, at the centre site, vanishes. All sites can therefore
be compared against the same three terms. -/
theorem phase_sum (θ : Wells 3) (i : ZMod 3) :
    outputAngle θ i = θ i + (1/300) *
      (Real.sin (3*(θ 0-θ i)) + Real.sin (3*(θ 1-θ i)) + Real.sin (3*(θ 2-θ i))) := by
  have he := total_at (fun k => Real.sin (3*(θ k-θ i))) i
  simp only [totalAngle,sub_self,mul_zero,Real.sin_zero,zero_add] at he
  rw [outputAngle,he]

theorem slope_gap {u v : ℝ} (h : u ≤ v) (hl : -(π/12) ≤ u) (hr : v ≤ π/12) :
    300*rate*(v-u) ≤ Real.sin (3*v)-Real.sin (3*u) ∧
    Real.sin (3*v)-Real.sin (3*u) ≤ 3*(v-u) := by
  rcases h.eq_or_lt with rfl|hp
  · simp
  obtain ⟨c,⟨ha,hb⟩,he⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
    (show 3*u < 3*v by linarith) Real.continuous_sin.continuousOn
    (fun t _ => Real.hasDerivAt_sin t)
  rw [eq_div_iff (by linarith)] at he
  have hc : |c| ≤ π/4 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg c)
    (by linarith [Real.pi_pos] : π/4 ≤ π) hc
  rw [Real.cos_pi_div_four,Real.cos_abs] at hs
  unfold rate
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hp.le),
    mul_le_mul_of_nonneg_right (Real.cos_le_one c) (sub_nonneg.mpr hp.le)]

/-- The ordered gap keeps its sign, and contracts by at least the arc factor.
This stronger statement excludes a pairwise expansion inside a shrinking arc. -/
theorem ordered_gap (θ : Wells 3) {a b : ℝ} (h : ∀ k, θ k ∈ Set.Icc a b)
    (hw : b-a ≤ π/12) (i j : ZMod 3) (ho : θ i ≤ θ j) :
    (1-3/100)*(θ j-θ i) ≤ outputAngle θ j - outputAngle θ i ∧
    outputAngle θ j - outputAngle θ i ≤ (1-3*rate)*(θ j-θ i) := by
  have hs (k : ZMod 3) := slope_gap (sub_le_sub_left ho (θ k))
    (by linarith [(h k).1,(h j).2]) (by linarith [(h k).2,(h i).1])
  rw [phase_sum,phase_sum]
  constructor <;> linarith [(hs 0).1,(hs 1).1,(hs 2).1,(hs 0).2,(hs 1).2,(hs 2).2]

theorem phase_cos (θ : Wells 3) {a b : ℝ} (h : ∀ k, θ k ∈ Set.Icc a b)
    (hw : b-a ≤ π/12) (i j : ZMod 3) :
    Real.cos (θ i-θ j) ≤ Real.cos (outputAngle θ i-outputAngle θ j) := by
  have he (p q : ZMod 3) (ho : θ p ≤ θ q) :
      Real.cos (θ q-θ p) ≤ Real.cos (outputAngle θ q-outputAngle θ p) := by
    obtain ⟨hl,hr⟩ := ordered_gap θ h hw p q ho
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith)
      (by linarith [(h q).2,(h p).1,Real.pi_pos])
      (by linarith [mul_nonneg rate_pos.le (sub_nonneg.mpr ho)])
  rcases le_total (θ j) (θ i) with hij|hij
  · exact he j i hij
  · rw [← neg_sub (θ j),Real.cos_neg,← neg_sub (outputAngle θ j),Real.cos_neg]
    exact he i j hij

theorem lifted_edge {x : Tri} {θ : Wells 3} (h : ∀ i, Lifted (x i) (θ i))
    (i j : ZMod 3) :
    ‖x i - x j‖^2 = ‖x i‖^2 + ‖x j‖^2 - 2*‖x i‖*‖x j‖*Real.cos (θ i-θ j) := by
  have he : realGram x i j = ‖x i‖*‖x j‖*Real.cos (θ i-θ j) := by
    have hr (k : ZMod 3) : (x k).re = ‖x k‖ * Real.cos (θ k) := by
      simpa [frame,rotor_zero] using frame_re (h k) 0
    have hm (k : ZMod 3) : (x k).im = ‖x k‖ * Real.sin (θ k) := by
      simpa [frame,rotor_zero] using frame_im (h k) 0
    rw [realGram,raw,Complex.mul_re,Complex.conj_re,Complex.conj_im,hr,hr,hm,hm,Real.cos_sub]
    ring
  change edge x i j = _
  rw [← edge_formula,readEdge,he,intensities,intensities]
  ring

theorem sync_edge {x : Tri} (hx : Admitted x) (i j : ZMod 3) :
    ‖phaseStep x i - phaseStep x j‖^2 ≤ ‖stage x i - stage x j‖^2 := by
  obtain ⟨a,ha⟩ := admitted_arc hx
  have hw : a+π/12-a ≤ π/12 := by linarith
  have hs := stage_arc hx ha hw
  unfold Arc at hs
  choose θ hθ using hs
  have hi (k : ZMod 3) := (hθ k).2
  have hn (k : ZMod 3) : ‖phaseStep x k‖ = ‖stage x k‖ := norm_step _ _ _ _ _ _
  rw [lifted_edge (output_lift hx hi), lifted_edge hi,hn,hn]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (phase_cos θ (fun k => (hθ k).1) hw i j) (by positivity)) _

end TriOctagon.NPC
