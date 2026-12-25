module

public import TriOctagon.SmoothResponse

/-! GM01 E3–E5 and E10. A virtual-work test on the solutions themselves.
The two mass identifications are independent extra premises. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FrozenTest
open Stores Decay FieldWork Forces NewtonProof FrozenFields

def probe (m : ℝ) (Φ : Scalar) (H : Vector) (x a f τ : V) :=
  ∀ v w : V, HasDerivAt (fun t : ℝ =>
    energy m Φ H (x + t • v) (a + t • cross w a)) (-(dot f v + dot τ w)) 0

theorem line (x v : V) : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)

theorem recover {v w : V} (h : ∀ e, dot v e = dot w e) : v = w := by
  ext i
  have he := h (axis i)
  fin_cases i <;> simpa [axis,dot] using he

theorem identifies {G μ : ℝ} {ρ Φ : Scalar} {M H : Vector}
    (hg : Gravity G ρ Φ) (hm : Magnetic μ M H) (m : ℝ) (x a f τ : V) :
    probe m Φ H x a f τ ↔ f = totalForce m Φ H x a ∧ τ = cross a (H x) := by
  have base : probe m Φ H x a (totalForce m Φ H x a) (cross a (H x)) := by
    intro v w
    have he : HasDerivAt (fun t : ℝ => a + t • cross w a)
        (cross w (a + (0:ℝ) • cross w a)) 0 := by
      rw [zero_smul,add_zero]; exact line _ _
    simpa only [zero_smul,add_zero] using external hg hm m (line x v) he
  refine ⟨fun h => ⟨recover fun e => ?_,recover fun e => ?_⟩,?_⟩
  · simpa [dot] using neg_inj.mp ((h e 0).unique (base e 0))
  · simpa [dot] using neg_inj.mp ((h 0 e).unique (base 0 e))
  · rintro ⟨rfl,rfl⟩
    exact base

theorem calibrated {G μ : ℝ} {ρ Φ : Scalar} {M H : Vector}
    (hg : Gravity G ρ Φ) (hm : Magnetic μ M H)
    (m p r : ℝ) (x a z : V) (hg' : grad Φ x ≠ 0) (hz : z ≠ 0)
    (ht : m • z = totalForce m Φ H x a) :
    (probe m Φ H x a (totalForce p Φ H x a) (cross a (H x)) ∧
      r • z = totalForce p Φ H x a) ↔ p = m ∧ r = m := by
  rw [identifies hg hm]
  constructor
  · rintro ⟨⟨he,_⟩,hr⟩
    have hp := add_right_cancel he
    have hp' : -p = -m := smul_left_injective ℝ hg' hp
    exact ⟨neg_injective hp',smul_left_injective ℝ hz (hr.trans (he.trans ht.symm))⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,ht⟩

theorem degeneracies {m p r : ℝ} {Φ : Scalar} {H : Vector} {x a z : V}
    (ht : m • z = totalForce m Φ H x a) :
    (totalForce p Φ H x a = totalForce m Φ H x a ↔ p = m ∨ grad Φ x = 0) ∧
    (r • z = totalForce m Φ H x a ↔ r = m ∨ z = 0) := by
  constructor
  · rw [totalForce,totalForce,add_left_inj,← sub_eq_zero,← sub_smul,smul_eq_zero,
      sub_eq_zero,neg_inj]
  · rw [← ht,← sub_eq_zero,← sub_smul,smul_eq_zero,sub_eq_zero]

theorem posed {ι : Type*} (s : Finset ι) (b : ι → PosedSource.Body) (α κ G : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) (m : ℝ) (x a : V) :
    let ρ := fun x => ∑ i ∈ s, (PosedSource.density (b i) α κ x).1
    let M := BoundCurrent.magnetization s b α κ
    let Φ := phi G ρ
    let H := B (μ/(4*Real.pi)) M
    ∀ f τ : V, probe m Φ H x a f τ ↔ f = totalForce m Φ H x a ∧ τ = cross a (H x) := by
  intro ρ M Φ H
  have h := (ensemble_iff s b α κ G hμ Φ H).mpr ⟨rfl,rfl⟩
  exact identifies h.1 h.2 m x a

end TriOctagon.FrozenTest
