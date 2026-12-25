module

public import TriOctagon.Slab

/-! Positive-delay transport, one forced slab. The force may be merely
integrable. We integrate it before applying Picard–Lindelöf. -/
@[expose] public section
namespace TriOctagon.Slab
open Set Metric MeasureTheory EnergyFlow
open scoped RealInnerProductSpace NNReal Interval
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : ℝ → E → E} {p : ℝ → E} {R T : ℝ}

structure Regular (F : ℝ → E → E) : Prop where
  joint : Continuous (fun z : ℝ × E => F z.1 z.2)
  bounded : ∀ r : ℝ, 0 < r → ∃ K L : ℝ≥0, ∀ t : ℝ,
    LipschitzOnWith K (F t) {x | ‖x‖ ≤ r} ∧ ∀ x, ‖x‖ ≤ r → ‖F t x‖ ≤ L

def drive (F : ℝ → E → E) (p : ℝ → E) (R : ℝ) (t : ℝ) (y : E) :=
  F t (cap R (y + ∫ s in (0:ℝ)..t, p s))

theorem clipped (h : Regular F) (hr : 0 < R) (ht : 0 ≤ T)
    (hp : ∀ t, IntervalIntegrable p volume 0 t) (x : E) :
    ∃ g : ℝ → E, IntervalIntegrable g volume 0 T ∧
      ∀ t ∈ Icc 0 T, g t = F t (cap R (path x g 0 t)) + p t := by
  obtain ⟨K,L,H⟩ := h.bounded R hr
  let P := fun t : ℝ => ∫ s in (0:ℝ)..t, p s
  have hc : ContinuousOn P (Icc (-1) (T+1)) := by
    have hi : IntervalIntegrable p volume (-1) (T+1) := (hp (-1)).symm.trans (hp _)
    have hh := (path_ac 0 hi).continuousOn
    rw [uIcc_of_le (by linarith)] at hh
    have hq : ContinuousOn (fun t => path 0 p (-1) t - path 0 p (-1) 0) (Icc (-1) (T+1)) :=
      hh.sub continuousOn_const
    apply hq.congr
    intro t _
    simp only [path,zero_add,intervalIntegral.integral_interval_sub_left
      ((hp (-1)).symm.trans (hp t)) (hp (-1)).symm]
    rfl
  have hcap : Continuous (cap R : E → E) := by
    apply LipschitzWith.continuous (K := 2)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simpa [dist_eq_norm] using cap_bound hr x y
  let zero : Icc (-1:ℝ) (T+1) := ⟨0,by constructor <;> linarith⟩
  let a : ℝ≥0 := ⟨(L:ℝ)*(T+1),by positivity⟩
  have hpl : IsPicardLindelof (drive F p R) zero x a 0 L (K*2) := by
    constructor
    · intro t _
      apply LipschitzWith.lipschitzOnWith
      apply lipschitzWith_iff_dist_le_mul.mpr
      intro y z
      apply ((H t).1.dist_le_mul (cap R (y+P t)) (cap_norm hr _) (cap R (z+P t)) (cap_norm hr _)).trans
      rw [NNReal.coe_mul,NNReal.coe_ofNat,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      rw [← dist_add_right y z (P t),dist_eq_norm,dist_eq_norm]
      exact cap_bound hr _ _
    · intro y _
      exact h.joint.comp_continuousOn (continuousOn_id.prodMk
        (hcap.comp_continuousOn (continuousOn_const.add hc)))
    · exact fun t _ y _ => (H t).2 _ (cap_norm hr _)
    · change L * max (T+1-0) (0-(-1)) ≤ (L:ℝ)*(T+1) - ((0:ℝ≥0):ℝ)
      rw [sub_zero,zero_sub,neg_neg,max_eq_left (by linarith),NNReal.coe_zero,sub_zero]
  obtain ⟨y,hy,hd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change y 0 = x at hy
  let d := fun t => drive F p R t (y t)
  have hd' (t : ℝ) (hh : t ∈ Icc 0 T) : HasDerivAt y (d t) t :=
    (hd t ⟨by linarith [hh.1],by linarith [hh.2]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [hh.1]) (by linarith [hh.2]))
  have hyc : ContinuousOn y (Icc 0 T) := fun t h₁ => (hd' t h₁).continuousAt.continuousWithinAt
  have hdc : ContinuousOn d (Icc 0 T) :=
    h.joint.comp_continuousOn (continuousOn_id.prodMk (hcap.comp_continuousOn
      (hyc.add (hc.mono (Icc_subset_Icc (by norm_num) (by linarith))))))
  have hi : IntervalIntegrable d volume 0 T := hdc.intervalIntegrable_of_Icc ht
  refine ⟨fun t => d t + p t,hi.add (hp T),fun t hh => ?_⟩
  have hs : [[(0:ℝ),t]] ⊆ [[(0:ℝ),T]] := by
    rw [uIcc_of_le hh.1,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hh.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hj => hd' s (by have := hs hj; rwa [uIcc_of_le ht] at this)) (hi.mono_set hs)
  rw [path,intervalIntegral.integral_add (hi.mono_set hs) (hp t),he,hy,← add_assoc,add_sub_cancel]
  rfl

end
end TriOctagon.Slab
