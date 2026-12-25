module

public import TriOctagon.ArcTraces
public import Mathlib.MeasureTheory.Function.Holder

/-! Local source work against time-dependent test functions. -/
@[expose] public section
noncomputable section

namespace TriOctagon.WeakWork
open MeasureTheory Filter Set CarrierWork CutBalance ArcTraces
open scoped Interval RealInnerProductSpace

variable {a b l r : ℝ}

theorem ac_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E →L[ℝ] F} {g : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => f x (g x)) a b := by
  obtain ⟨A,hA⟩ := hf.exists_bound
  obtain ⟨B,hB⟩ := hg.exists_bound
  unfold AbsolutelyContinuousOnInterval at hf hg
  apply squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_
    (by simpa using (hg.const_mul A).add (hf.const_mul B))
  rw [eventually_inf_principal]
  filter_upwards with (n,I) hI
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  gcongr with i hi
  simp only [AbsolutelyContinuousOnInterval.disjWithin,mem_ofPred_eq] at hI
  refine (dist_triangle _ (f (I i).1 (g (I i).2)) _).trans (add_le_add ?_ ?_)
  · simp only [dist_eq_norm,← map_sub]
    exact ((f _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hA _ (hI.1 i hi).1) (norm_nonneg _))
  · simp only [dist_eq_norm,← sub_apply]
    rw [mul_comm B]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (hB _ (hI.1 i hi).2) (norm_nonneg _))

theorem ac_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t => ⟪f t,g t⟫) a b :=
  ac_apply ((innerSL ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval hf) hg

abbrev Weight (l r : ℝ) := Lp ℝ ⊤ (ArcTraces.measure l r)
def M : Weight l r →L[ℝ] Space l r →L[ℝ] Space l r :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (ArcTraces.measure l r) ⊤ 2 2

variable {X Y Xs Ys : Space l r} {V : Weight l r} {x y v : ℝ → ℝ}

theorem mult (V : Weight l r) (X : Space l r) :
    (fun s => M V X s) =ᵐ[ArcTraces.measure l r] fun s => V s * X s :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) V X

theorem self_adjoint (V : Weight l r) (X Y : Space l r) :
    ⟪M V X,Y⟫ = ⟪M V Y,X⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mult V X,mult V Y] with s hs ht
  simp only [Real.inner_apply,hs,ht]
  ring

theorem weighted (hl : l ≤ r)
    (hv : (fun s => V s) =ᵐ[ArcTraces.measure l r] v)
    (hx : (fun s => X s) =ᵐ[ArcTraces.measure l r] x)
    (hy : (fun s => Y s) =ᵐ[ArcTraces.measure l r] y) :
    ⟪M V X,Y⟫ = ∫ s in l..r, v s*x s*y s := by
  refine pairing hl ?_ hy
  filter_upwards [mult V X,hv,hx] with s hs ht hu
  exact hs.trans (congrArg₂ (· * ·) ht hu)

theorem spatial (hl : l ≤ r) (hx : Rep X Xs x) (hy : Rep Y Ys y)
    (hv : (fun s => V s) =ᵐ[ArcTraces.measure l r] v)
    (hc : AbsolutelyContinuousOnInterval v l r)
    (hbd : v r * (x r*y r) = v l * (x l*y l)) :
    ⟪M V X,Ys⟫ + ⟪M V Y,Xs⟫ = -(∫ s in l..r, deriv v s * (x s*y s)) := by
  have h₁ := hy.ac.intervalIntegrable_deriv.continuousOn_mul (hc.fun_mul hx.ac).continuousOn
  have h₂ := hx.ac.intervalIntegrable_deriv.continuousOn_mul (hc.fun_mul hy.ac).continuousOn
  rw [weighted hl hv hx.value hy.slope,weighted hl hv hy.value hx.slope,
    ← intervalIntegral.integral_add h₁ h₂]
  have hh := hc.integral_mul_deriv_eq_deriv_mul (hx.ac.fun_mul hy.ac)
  rw [hbd,sub_self,zero_sub] at hh
  rw [← hh]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hx.ac.ae_differentiableAt,hy.ac.ae_differentiableAt] with s hs ht hmem
  have hm := uIoc_subset_uIcc hmem
  change _ = v s * deriv (x * y) s
  rw [((hs hm).hasDerivAt.mul (ht hm).hasDerivAt).deriv]
  ring

def tested (V : Weight l r) (X Y : Space l r) := (⟪M V X,X⟫ + ⟪M V Y,Y⟫)/2

theorem tested_eq (hl : l ≤ r) (hx : Rep X Xs x) (hy : Rep Y Ys y)
    (hv : (fun s => V s) =ᵐ[ArcTraces.measure l r] v)
    (hc : ContinuousOn v (uIcc l r)) :
    tested V X Y = ∫ s in l..r, v s * density (x s) (y s) := by
  have h₁ : IntervalIntegrable (fun s => v s*x s*x s) volume l r :=
    ((hc.mul hx.ac.continuousOn).mul hx.ac.continuousOn).intervalIntegrable
  have h₂ : IntervalIntegrable (fun s => v s*y s*y s) volume l r :=
    ((hc.mul hy.ac.continuousOn).mul hy.ac.continuousOn).intervalIntegrable
  rw [tested,weighted hl hv hx.value hx.value,weighted hl hv hy.value hy.value,
    ← intervalIntegral.integral_add h₁ h₂,div_eq_mul_inv,← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [density]
  ring

variable {W : ℝ → Weight l r} {P Q G : ℝ → Space l r} {t : ℝ}

theorem tested_ac (hw : AbsolutelyContinuousOnInterval W a b)
    (hp : AbsolutelyContinuousOnInterval P a b) (hq : AbsolutelyContinuousOnInterval Q a b) :
    AbsolutelyContinuousOnInterval (fun t => tested (W t) (P t) (Q t)) a b := by
  have hm := (M (l := l) (r := r)).lipschitzWith.comp_absolutelyContinuousOnInterval hw
  have hh := ((ac_inner (ac_apply hm hp) hp).add (ac_inner (ac_apply hm hq) hq)).const_mul (1/2)
  convert hh using 1
  funext s
  simp only [tested,Function.comp_apply,Pi.add_apply]
  ring

theorem tested_diff (hw : HasDerivAt W V t)
    (hp : HasDerivAt P X t) (hq : HasDerivAt Q Y t) :
    HasDerivAt (fun s => tested (W s) (P s) (Q s))
      (tested V (P t) (Q t) + ⟪M (W t) (P t),X⟫ + ⟪M (W t) (Q t),Y⟫) t := by
  have hm := (M (l := l) (r := r)).hasFDerivAt.comp_hasDerivAt t hw
  have hp' := (hm.clm_apply hp).inner ℝ hp
  have hq' := (hm.clm_apply hq).inner ℝ hq
  convert (hp'.add hq').div_const 2 using 1
  · rfl
  simp only [tested,Function.comp_apply,inner_add_left,self_adjoint (W t) X (P t),
    self_adjoint (W t) Y (Q t)]
  ring

variable {p q g ψ : Field} {c : ℝ}

def weakTerm (l r : ℝ) (p q g ψ : Field) (c t : ℝ) :=
  (∫ s in l..r, deriv (fun u => ψ u s) t * density (p t s) (q t s)) +
  (∫ s in l..r, deriv (ψ t) s * flux c (p t s) (q t s)) +
  (∫ s in l..r, ψ t s * p t s * g t s)

/-- A test slice and its temporal derivative represented in L∞. -/
structure Slice (W : ℝ → Weight l r) (ψ : Field) (t : ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval (ψ t) l r
  value : (fun s => W t s) =ᵐ[ArcTraces.measure l r] ψ t
  slope : ∃ V, HasDerivAt W V t ∧
    (fun s => V s) =ᵐ[ArcTraces.measure l r] (fun s => deriv (fun u => ψ u s) t)
  ct : ContinuousOn (fun s => deriv (fun u => ψ u s) t) (uIcc l r)

theorem weak_derivative (hl : l ≤ r) (h : Law P Q G p q c t)
    (hg : (fun s => G t s) =ᵐ[ArcTraces.measure l r] g t)
    (hw : Slice W ψ t) (hbd : ψ t r * (p t r*q t r) = ψ t l * (p t l*q t l)) :
    HasDerivAt (fun s => tested (W s) (P s) (Q s)) (weakTerm l r p q g ψ c t) t := by
  obtain ⟨ps,qs,hp,hq,h₁,h₂⟩ := h.step
  obtain ⟨V,hv,hd⟩ := hw.slope
  have hh := tested_diff hv h₁ h₂
  rw [tested_eq hl hp hq hd hw.ct,inner_sub_right,inner_neg_right,
    real_inner_smul_right,real_inner_smul_right,weighted hl hw.value hp.value hg] at hh
  have hi : (∫ s in l..r, deriv (ψ t) s * flux c (p t s) (q t s)) =
      c * (∫ s in l..r, deriv (ψ t) s * (p t s*q t s)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [flux]
    ring
  unfold weakTerm
  rw [hi]
  convert hh using 1
  linear_combination c * (spatial hl hp hq hw.value hw.ac hbd)

/-- Integrated distributional equation for zero time-end test values.
The spatial boundary condition permits periodic data with periodic tests
as well as tests supported in the interior. -/
theorem distributional (hl : l ≤ r)
    (hp : AbsolutelyContinuousOnInterval P a b) (hq : AbsolutelyContinuousOnInterval Q a b)
    (he : ∀ᵐ t, t ∈ Ι a b → Law P Q G p q c t ∧
      (fun s => G t s) =ᵐ[ArcTraces.measure l r] g t)
    (hw : AbsolutelyContinuousOnInterval W a b)
    (hw₀ : W a = 0) (hw₁ : W b = 0)
    (hs : ∀ᵐ t, t ∈ Ι a b → Slice W ψ t ∧
      ψ t r * (p t r*q t r) = ψ t l * (p t l*q t l)) :
    IntervalIntegrable (weakTerm l r p q g ψ c) volume a b ∧
      (∫ t in a..b, weakTerm l r p q g ψ c t) = 0 := by
  have ha := tested_ac hw hp hq
  have ht : ∀ᵐ t, t ∈ Ι a b →
      deriv (fun s => tested (W s) (P s) (Q s)) t = weakTerm l r p q g ψ c t := by
    filter_upwards [he,hs] with t ht hu hi
    exact (weak_derivative hl (ht hi).1 (ht hi).2 (hu hi).1 (hu hi).2).deriv
  constructor
  · rw [intervalIntegrable_iff]
    apply (intervalIntegrable_iff.mp ha.intervalIntegrable_deriv).congr
    exact (ae_restrict_iff' measurableSet_uIoc).mpr ht
  · rw [← intervalIntegral.integral_congr_ae ht,ha.integral_deriv_eq_sub]
    simp [tested,hw₀,hw₁]

end TriOctagon.WeakWork
