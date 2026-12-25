module

public import TriOctagon.Product
public import TriOctagon.ZeroStratum

/-! Atlas 08. Verify the actual ordered two-angle factor and its off-axis control. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Product
open Coherence
open scoped ComplexConjugate Real

def mix (b : ℝ) : H →ₗ[ℂ] H where
  toFun x i := Real.cos b * x i - Complex.I * Real.sin b * x (1-i)
  map_add' x y := by funext i; simp; ring
  map_smul' c x := by funext i; simp; ring

def phasePair (a : ℝ) : H →ₗ[ℂ] H where
  toFun x i := cis (if i = 0 then -a else a) * x i
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp; ring

def helicity (a b : ℝ) := (phasePair a).comp (mix b)
def fixedB := helicity (2*π*(61/250)) (π*(61/250))

theorem mix_unitary (b : ℝ) : IsUnitary (mix b) := by
  intro x y
  have h : (Real.cos b:ℂ)^2 + (Real.sin b:ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq b
  simp only [overlap,mix,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,sub_self,
    map_sub,map_mul,Complex.conj_ofReal,Complex.conj_I]
  calc
    _ = ((Real.cos b:ℂ)^2 - Complex.I^2 * (Real.sin b:ℂ)^2) * overlap x y := by
      unfold overlap
      ring
    _ = _ := by rw [Complex.I_sq,neg_one_mul,sub_neg_eq_add,h,one_mul]; rfl

theorem paired_unitary (a : ℝ) : IsUnitary (phasePair a) := by
  intro x y
  have hc (r : ℝ) : conj (cis r) * cis r = 1 := by
    rw [mul_comm,cis_sub,sub_self]
    simp [cis]
  have he (i : Fin 2) :
      conj (phasePair a x i) * phasePair a y i = conj (x i) * y i := by
    let r := if i = 0 then -a else a
    change conj (cis r * x i) * (cis r * y i) = _
    rw [map_mul]
    calc
      _ = (conj (cis r)*cis r) * (conj (x i)*y i) := by ring
      _ = _ := by rw [hc,one_mul]
  rw [overlap,he,he]; rfl

theorem helicity_unitary (a b : ℝ) : IsUnitary (helicity a b) := by
  intro x y
  exact (paired_unitary a _ _).trans (mix_unitary b x y)

theorem normalized_eigenbra {B : H →ₗ[ℂ] H} {χ : H} {μ : ℂ}
    (hb : IsUnitary B) (hn : overlap χ χ = 1) (he : B χ = μ • χ) :
    Eigenbra B χ μ := by
  have h := hb χ χ
  have hr (c : ℂ) : overlap χ (c • χ) = c * overlap χ χ := by
    simp [overlap]
    ring
  rw [he,overlap_left,hr,hn,mul_one,mul_comm,Complex.mul_conj] at h
  apply bra_of_unitary hb he
  exact Complex.ofReal_injective (by simpa using h)

theorem fixed_reduction (A : C3 →ₗ[ℂ] C3) {χ : H} {μ : ℂ}
    (hn : overlap χ χ = 1) (he : fixedB χ = μ • χ) (n : ℕ) (ψ : Six) :
    extract χ ((transfer A fixedB)^[n] ψ) = μ^n • (A : C3 → C3)^[n] (extract χ ψ) :=
  extraction A (normalized_eigenbra (helicity_unitary _ _) hn he) n ψ

/-- If A is nonzero, testing the first step on all inputs forces a left eigenbra. -/
theorem necessary {A : C3 →ₗ[ℂ] C3} (ha : ∃ f, A f ≠ 0) (B : H →ₗ[ℂ] H)
    (b : H) (μ : ℂ) : (∀ ψ, extract b (transfer A B ψ) = μ • A (extract b ψ)) ↔
      Eigenbra B b μ := by
  refine ⟨fun h => ?_, fun h => one_step A h⟩
  obtain ⟨f,hf⟩ := ha
  intro y
  have hp : transfer A B (prepare 1 y f) = prepare 1 (B y) (A f) := by
    funext i j
    have he : (fun k => A (prepare 1 y f k) j) = A f j • y := by
      funext k
      simp [prepare,mul_comm]
    rw [transfer,he,map_smul]
    simp [prepare,mul_comm]
  have eq := h (prepare 1 y f)
  rw [hp,prepared_overlap,prepared_overlap,one_mul,one_mul,map_smul,smul_smul] at eq
  have hx : ∃ j, A f j ≠ 0 := by
    by_contra! hzero
    exact hf (funext hzero)
  obtain ⟨j,hj⟩ := hx
  exact mul_right_cancel₀ hj (congrFun eq j)

theorem generic_failure (μ : ℂ) : ¬ Eigenbra fixedB firstAxis μ := by
  intro he
  have hb : 0 < Real.sin (π*(61/250)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : (Real.sin (π*(61/250)) : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h := he (fun i => if i = 0 then 0 else 1)
  simp [overlap,firstAxis,fixedB,helicity,phasePair,mix,cis,Complex.exp_ne_zero,
    Complex.I_ne_zero] at h
  exact hc (by simpa using h)

end TriOctagon.Product
