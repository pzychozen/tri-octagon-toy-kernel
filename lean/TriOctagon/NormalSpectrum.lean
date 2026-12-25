module

public import TriOctagon.NormalDescent

/-! NPC §3, the same local theorem in the paper's M₃ notation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NormalForms
open Matrix Symmetry

variable (p : Profile)

/-- σ R⁻¹ − 11ᵀ acting on Cartesian imaginary displacements. -/
def M₃ (v : Vec) : Vec := fun i => ((∑ j, p.r j) / p.r i) * v i - ∑ j, v j

theorem response (v : Vec) : block p 0 *ᵥ v = v - p.g • M₃ p v := by
  funext i
  rw [act,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,M₃]
  have hr := (p.pos i).ne'
  field_simp
  linear_combination -v i * diagonal_balance p i

theorem eigvec_ne (t : ℝ) (j : Site) :
    ((symmetric p t).eigenvectorBasis j).ofLp ≠ 0 := by
  intro he
  exact (symmetric p t).eigenvectorBasis.orthonormal.ne_zero j
    (by ext k; exact congrFun he k)

/-- Convert the positive transverse M₃ eigenvalues to the ordered response.
The unit H mode is exempt, and has only the fixed-profile direction. -/
theorem stable_from_spectrum
    (ha : ∀ (a : ℝ) (v : Vec), v ≠ 0 → block p 1 *ᵥ v = a • v → |a| < 1)
    (hp : ∀ (μ : ℝ) (v : Vec), v ≠ 0 → 0 < μ → M₃ p v = μ • v →
      |(1-9*p.l)*(1-p.g*μ)| < 1) : Stable p := by
  refine ⟨fun i => ha _ _ (eigvec_ne p 1 i) ((symmetric p 1).mulVec_eigenvectorBasis i),?_⟩
  intro i hi
  let b := (symmetric p 0).eigenvalues i
  let v := ((symmetric p 0).eigenvectorBasis i).ofLp
  have he : block p 0 *ᵥ v = b • v := (symmetric p 0).mulVec_eigenvectorBasis i
  have hv : v ≠ 0 := eigvec_ne p 0 i
  have hb : b < 1 := lt_of_le_of_ne (phase_bound p hv he) hi
  have hn := p.coupling.ne'
  let μ := (1-b)/p.g
  have hμ : 0 < μ := div_pos (sub_pos.mpr hb) p.coupling
  have hm : M₃ p v = μ • v := by
    rw [response] at he
    funext j
    have hj := congrFun he j
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hj
    rw [Pi.smul_apply,smul_eq_mul]
    unfold μ
    field_simp
    linarith
  have hm' := hp μ v hv hμ hm
  rw [show 1-p.g*μ = b by unfold μ; field_simp; ring] at hm'
  exact hm'

theorem circle_iff (x : Tri) :
    x ∈ circle p ↔ ∃ θ : ℝ, x = rotate (Complex.exp ((θ:ℂ)*Complex.I)) (base p) := by
  constructor
  · rintro ⟨c,hc,rfl⟩
    have he := Complex.norm_mul_exp_arg_mul_I c
    rw [hc,Complex.ofReal_one,one_mul] at he
    exact ⟨c.arg,by rw [he]⟩
  · rintro ⟨θ,rfl⟩
    exact ⟨_,Complex.norm_exp_ofReal_mul_I θ,rfl⟩

theorem spectral_descent
    (ha : ∀ (a : ℝ) (v : Vec), v ≠ 0 → block p 1 *ᵥ v = a • v → |a| < 1)
    (hp : ∀ (μ : ℝ) (v : Vec), v ≠ 0 → 0 < μ → M₃ p v = μ • v →
      |(1-9*p.l)*(1-p.g*μ)| < 1) :
    ∃ U : Set Tri, IsOpen U ∧ circle p ⊆ U ∧
      (∀ x ∈ U, regular p x ∧ (x ∉ circle p → potential p (update p x) < potential p x)) ∧
      ∀ x ∈ circle p, update p x = x :=
  local_descent p (stable_from_spectrum p ha hp)

end TriOctagon.NormalForms
