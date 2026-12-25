module

public import TriOctagon.MomentLaw

/-!
# GM01 E7, transverse field on a nonzero Fourier mode

The wavevector is real. Magnetization and field coefficients may be
complex. The hypotheses are the Fourier-space field equations.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.TransverseMode

open Stores

abbrev Mode := Fin 3 → ℂ

def along (k : V) (w : Mode) : ℂ := k 0 * w 0 + k 1 * w 1 + k 2 * w 2

def turn (k : V) (w : Mode) : Mode :=
  ![k 1*w 2-k 2*w 1, k 2*w 0-k 0*w 2, k 0*w 1-k 1*w 0]

def projection (k : V) (w : Mode) : Mode :=
  fun i => w i - k i * along k w / (dot k k : ℂ)

theorem triple (k : V) (w : Mode) (i : Fin 3) :
    turn k (turn k w) i = k i * along k w - (dot k k : ℂ) * w i := by
  fin_cases i <;> simp [turn,along,dot] <;> ring

theorem gauss {k : V} (hk : 0 < dot k k) (w : Mode) :
    along k (projection k w) = 0 := by
  have hn : (dot k k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold along projection
  field_simp
  simp only [along,dot,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem ampere (k : V) (w : Mode) : turn k (projection k w - w) = 0 := by
  funext i
  fin_cases i <;> simp [turn,projection] <;> ring

theorem solution {k : V} (hk : 0 < dot k k) {μ : ℝ} (hμ : μ ≠ 0) (M B : Mode) :
    (along k B = 0 ∧ turn k ((fun i => B i / (μ : ℂ)) - M) = 0) ↔
    B = (μ : ℂ) • projection k M := by
  have hn : (dot k k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hu : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  constructor
  · rintro ⟨hg,ha⟩
    funext i
    have he := triple k ((fun j => B j / (μ : ℂ)) - M) i
    rw [ha,show turn k 0 = 0 by funext j; fin_cases j <;> simp [turn]] at he
    have hl : along k ((fun j => B j / (μ : ℂ)) - M) = -along k M := by
      unfold along at hg ⊢
      simp only [Pi.sub_apply]
      field_simp
      linear_combination hg
    rw [hl,Pi.sub_apply,Pi.zero_apply] at he
    simp only [projection,Pi.smul_apply,smul_eq_mul]
    field_simp at he ⊢
    linear_combination he
  · rintro rfl
    constructor
    · rw [show along k ((μ : ℂ) • projection k M) = μ * along k (projection k M) by
        simp only [along,Pi.smul_apply,smul_eq_mul]; ring,gauss hk,mul_zero]
    simpa [hu] using ampere k M

end TriOctagon.TransverseMode
