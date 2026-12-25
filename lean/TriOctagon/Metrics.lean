module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-! NRG, general SPD criterion. An invertible real T gives the coordinate
change from the original variables to a real eigenbasis. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Metrics
open Matrix
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev EndR (ι : Type) := Matrix ι ι ℝ

def HasMetric (J : EndR ι) := ∃ G : EndR ι, G.PosDef ∧ G*J = Jᵀ*G
def RealDiagonal (J : EndR ι) := ∃ (T : EndR ι) (d : ι → ℝ),
  IsUnit T ∧ T*J = diagonal d * T

theorem from_coordinates {J T : EndR ι} {d : ι → ℝ} (h : IsUnit T)
    (hd : T*J = diagonal d * T) : (Tᵀ*T).PosDef ∧ Tᵀ*T*J = Jᵀ*(Tᵀ*T) := by
  constructor
  · simpa [conjTranspose_eq_transpose_of_trivial] using
      (PosDef.one (n := ι) (R := ℝ)).conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit h)
  · have ht := congrArg Matrix.transpose hd
    rw [transpose_mul,transpose_mul,diagonal_transpose] at ht
    rw [Matrix.mul_assoc,hd,← Matrix.mul_assoc Jᵀ,ht,Matrix.mul_assoc]

theorem square_factor {G : EndR ι} (hg : G.PosDef) :
    ∃ Q : EndR ι, IsUnit Q ∧ Qᵀ*Q = G := by
  let Q := CFC.sqrt G
  have hq : Q.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : Q*Q = G := CFC.sqrt_mul_sqrt_self G hg.posSemidef.nonneg
  have ht := hq.isHermitian.eq
  rw [conjTranspose_eq_transpose_of_trivial] at ht
  exact ⟨Q,isUnit_mul_self_iff.mp (hs.symm ▸ hg.isUnit),by rw [ht,hs]⟩

theorem to_symmetric {J Q : EndR ι} (h : IsUnit Q) (hb : Qᵀ*Q*J = Jᵀ*(Qᵀ*Q)) :
    (Q*J*Q⁻¹).IsHermitian := by
  have hn := nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp h)
  have ht : Qᵀ * (Q⁻¹)ᵀ = 1 := by rw [← transpose_mul,hn,transpose_one]
  change (Q*J*Q⁻¹)ᴴ = _
  rw [conjTranspose_eq_transpose_of_trivial,transpose_mul,transpose_mul]
  apply (IsUnit.of_mul_eq_one _ ht).mul_left_cancel
  apply h.mul_right_cancel
  rw [← Matrix.mul_assoc Qᵀ,ht,one_mul,Matrix.mul_assoc Jᵀ,← hb,
    Matrix.mul_assoc Qᵀ (Q*J*Q⁻¹),Matrix.mul_assoc (Q*J),hn,mul_one,Matrix.mul_assoc]

theorem spectral_coordinates {M : EndR ι} (hm : M.IsHermitian) :
    RealDiagonal M := by
  let U : EndR ι := hm.eigenvectorUnitary
  have hu : star U * U = 1 := hm.eigenvectorUnitary.property.1
  have he : star U * M * U = diagonal (RCLike.ofReal ∘ hm.eigenvalues) := by
    have he' := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at he'
    simpa [U] using he'
  refine ⟨star U,RCLike.ofReal ∘ hm.eigenvalues,IsUnit.of_mul_eq_one _ hu,?_⟩
  rw [← he,Matrix.mul_assoc (star U * M),show U * star U = 1 from
    hm.eigenvectorUnitary.property.2,mul_one]

theorem criterion (J : EndR ι) : HasMetric J ↔ RealDiagonal J := by
  constructor
  · rintro ⟨G,hg,hb⟩
    obtain ⟨Q,hq,rfl⟩ := square_factor hg
    obtain ⟨U,d,hu,he⟩ := spectral_coordinates (to_symmetric hq hb)
    refine ⟨U*Q,d,hu.mul hq,?_⟩
    have hn := nonsing_inv_mul Q ((isUnit_iff_isUnit_det Q).mp hq)
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (diagonal d),← he,
      Matrix.mul_assoc U,Matrix.mul_assoc (Q*J),hn,mul_one]
  · rintro ⟨T,d,ht,he⟩
    exact ⟨_,from_coordinates ht he⟩

end TriOctagon.Metrics
