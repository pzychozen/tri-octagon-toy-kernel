module

public import TriOctagon.PhaseScaleModes

/-! All finite angles have the same sixth harmonic in their fourth seed coefficient at arbitrary phase strength. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Real

theorem synchronization {f : ℝ → Tri} {j : J} {c : Common}
    (h : Shape f j c φ) (z : ℝ) :
    Shape (fun t => Native.sync z (f t))
      (multiply j (turnJet (-9*z*j.A) (z*d₅ j)))
      (multiplyC j (turnJet (-9*z*j.A) (z*d₅ j)) c
        (turnCommon (-9*z*j.A) (z*h₃ j c) (z*h₅ j c))) φ := by
  apply product h
  apply turn_shape
  intro i
  have hh := (h.force i).scale z
  rw [H1,H3,H5] at hh
  convert hh using 1
  · funext t
    simp [force,Native.kick]
  all_goals ring

/-- The same twelve coefficients work for every seed direction. -/
theorem all_modes (g ε z : ℝ) (n : ℕ) :
    ∃ (j : J) (c : Common), j.A = ((1-3*g)*(1-9*z))^n ∧
      ∀ φ : ℝ, Shape (fun t => run g ε φ n t z) j c φ := by
  induction n with
  | zero =>
    refine ⟨(⟨1,0,0,1,0,0⟩:J),⟨0,0,0,0,0,0⟩,by simp,?_⟩
    intro ψ i
    constructor
    · simpa [PhaseResponse.run,seed,x,u] using EvenJ.const 1
    · refine ⟨_,?_,Eventually.of_forall (fun _ => rfl)⟩
      simpa [v,w,y] using EvenJ.const (q ψ i)
  | succ n ih =>
    obtain ⟨j,c,hj,h⟩ := ih
    have hp (ψ : ℝ) := synchronization ((h ψ).pre g ε) z
    simp only [PhaseResponse.run,Function.iterate_succ_apply',Native.step]
    refine ⟨_,_,?_,hp⟩
    simp only [multiply,turnJet,amplitude,hj,pow_succ]
    ring

theorem finite_factor {z : ℝ} (hb : (1-3*g)*(1-9*z) ≠ 0) (ε : ℝ) (n : ℕ) :
    ∃ K : ℝ, ∀ φ : ℝ, Tendsto (fun t => angle (run g ε φ n t z) φ / t^4)
      (𝓝[≠] 0) (𝓝 (K * sin (6*φ))) := by
  obtain ⟨j,c,hj,h⟩ := all_modes g ε z n
  let K := (j.R-j.X*j.D)/(2*j.A)
  refine ⟨K,?_⟩
  intro ψ
  obtain ⟨hn,_,⟨_,_,hd⟩,_⟩ := (h ψ).project
  have ha : j.A ≠ 0 := hj ▸ pow_ne_zero n hb
  have hD : j.A*√3 ≠ 0 := by positivity
  let r (t : ℝ) := -measure (run g ε ψ n t z) (q ψ)/measure (run g ε ψ n t z) (perp ψ)
  have hr : Tendsto (fun t => r t / t^4) (𝓝[≠] 0) (𝓝 (K * sin (6*ψ))) := by
    have he : -((j.R-j.X*j.D)*PhaseResponse.weight ψ)/(j.A*√3) = K * sin (6*ψ) := by
      unfold K PhaseResponse.weight
      field_simp
    rw [← he]
    apply ((fifth_term hn).neg.div (first_term hd) hD).congr'
    filter_upwards [self_mem_nhdsWithin,(first_term hd).eventually_ne hD] with t ht hd'
    change t ≠ 0 at ht
    have hp : measure (run g ε ψ n t z) (perp ψ) ≠ 0 := by intro hz; apply hd'; rw [hz,zero_div]
    simp only [r,Pi.div_apply]
    field_simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv : Tendsto r (𝓝[≠] 0) (𝓝 0) := by
    have he := hr.mul (ht.pow 4)
    rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
    apply he.congr'
    filter_upwards [self_mem_nhdsWithin] with t hne
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show t ≠ 0 from hne))
  have hw : Tendsto (dslope arctan 0) (𝓝 0) (𝓝 1) := by
    simpa [dslope_same,(hasDerivAt_arctan _).deriv] using
      (continuousAt_dslope_same.mpr (differentiableAt_arctan 0)).tendsto
  have hs := hr.mul (hw.comp hv)
  rw [mul_one] at hs
  apply hs.congr'
  exact Eventually.of_forall fun t => by
    change r t / t^4 * dslope arctan 0 (r t) = arctan (r t)/t^4
    rw [div_mul_eq_mul_div]
    simp [show r t * dslope arctan 0 (r t) = arctan (r t) by
      simpa using sub_smul_dslope arctan 0 (r t)]

end TriOctagon.PhaseScale
