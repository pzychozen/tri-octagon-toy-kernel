module
public import TriOctagon.TentSlope
public import TriOctagon.OrbitSlope

/-! Fixed finite-profile ports, including their free-transport derivative. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ContactPort
open PeriodicExchange OrbitSlope TentMetric ContinuousLinearMap Real
open scoped RealInnerProductSpace

variable {L : ℝ} [Fact (0 < L)] {ε a : ℝ}

def plus : Field L →L[ℝ] Sample L := combine 0 (combine (ContinuousLinearMap.id ℝ _) 0)
def minus : Field L →L[ℝ] Sample L := combine 0 (combine 0 (ContinuousLinearMap.id ℝ _))

theorem split_inject (u : Field L) :
    (inject u : Sample L) = (√2)⁻¹ • (plus u + minus u) := by
  change WithLp.toLp 2 (0,WithLp.toLp 2 ((√2)⁻¹ • u,(√2)⁻¹ • u)) =
    (√2)⁻¹ • (WithLp.toLp 2 (0,WithLp.toLp 2 (u,0)) +
      (WithLp.toLp 2 (0,WithLp.toLp 2 (0,u)) : Sample L))
  simp only [← WithLp.toLp_add,← WithLp.toLp_smul,Prod.smul_mk,Prod.mk_add_mk,
    smul_zero,zero_add,add_zero]

theorem generator (h : Contact L ε a) (c : ℝ) :
    ∃ W : Two →L[ℝ] Sample L, ∀ z,
      Jet (free c) (inject (tents L ε a z)) (W z) ∧ load (W z) = 0 ∧
      ‖W z‖^2 ≤ c^2*(2/ε^3)*‖z‖^2 := by
  have hl : ε < L/2 := by linarith [h.width,h.gap,h.shortest]
  obtain ⟨p,hp,ps,pb⟩ := derivative_exists ((L/2-a:ℝ):AddCircle L) h.width hl
  obtain ⟨r,hr,rs,rb⟩ := derivative_exists ((L/2+a:ℝ):AddCircle L) h.width hl
  let D := spread p r
  let W : Two →L[ℝ] Sample L := (√2)⁻¹ • ((-c) • (plus.comp D) + c • (minus.comp D))
  refine ⟨W,fun z => ⟨?_,?_,?_⟩⟩
  · have hd : HasDerivAt (fun t => slide t (tents L ε a z)) (D z) 0 := by
      have hz := (hp.const_smul z.fst).add (hr.const_smul z.snd)
      change HasDerivAt (fun t => slide t (z.fst • _ + z.snd • _)) _ _
      simp only [map_add,map_smul]
      exact hz
    have hm (b : ℝ) : HasDerivAt (fun t => move b t (tents L ε a z)) (b • D z) 0 := by
      have ht : HasDerivAt (fun s : ℝ => b*s) b 0 := by simpa using (hasDerivAt_id' 0).const_mul b
      have hx : HasDerivAt (fun t => slide t (tents L ε a z)) (D z) (b*0) := by simpa
      exact hx.scomp 0 ht
    have hx := plus.hasFDerivAt.comp_hasDerivAt 0 (hm (-c))
    have hy := minus.hasFDerivAt.comp_hasDerivAt 0 (hm c)
    unfold Jet
    rw [split_inject]
    simp only [map_smul,map_add]
    have he (t : ℝ) (u : Field L) : free c t (plus u) = plus (move (-c) t u) ∧
        free c t (minus u) = minus (move c t u) := by
      change WithLp.toLp 2 (0,WithLp.toLp 2 (move (-c) t u,move c t 0)) =
        (WithLp.toLp 2 (0,WithLp.toLp 2 (move (-c) t u,0)) : Sample L) ∧
        WithLp.toLp 2 (0,WithLp.toLp 2 (move (-c) t 0,move c t u)) =
        (WithLp.toLp 2 (0,WithLp.toLp 2 (0,move c t u)) : Sample L)
      simp only [map_zero,and_self]
    simp only [(he _ _).1,(he _ _).2]
    simp only [map_smul] at hx hy
    exact (hx.add hy).const_smul ((√2)⁻¹)
  · have hp' (v : Field L) : load (plus v) = 0 := rfl
    have hr' (v : Field L) : load (minus v) = 0 := rfl
    simp only [W,smul_apply,add_apply,comp_apply,map_add,map_smul,hp',hr',smul_zero,add_zero]
  · have hd : ‖D z‖^2 ≤ (2/ε^3)*‖z‖^2 := by
      change ‖z.fst • p + z.snd • r‖^2 ≤ _
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
        apart ps rs (separation h),norm_smul,norm_smul,mul_pow,mul_pow,WithLp.prod_norm_sq_eq_of_L2]
      linarith [mul_le_mul_of_nonneg_left pb (sq_nonneg ‖z.fst‖),
        mul_le_mul_of_nonneg_left rb (sq_nonneg ‖z.snd‖)]
    change ‖(√2)⁻¹ • ((-c) • plus (D z) + c • minus (D z))‖^2 ≤ _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,sq_sqrt (by norm_num),
      WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2 (α:=Field L)]
    simp [plus,minus,combine,norm_smul,mul_pow,sq_abs]
    linarith [mul_le_mul_of_nonneg_left hd (sq_nonneg c)]

end TriOctagon.ContactPort
