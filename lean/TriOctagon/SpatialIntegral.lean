module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Positivity

/-! WT §§3.1–3.2. Spatial assembly on L² of Hilbert-valued time slices. -/

@[expose] public section
noncomputable section
namespace TriOctagon.History
open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {S X E F : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {μ : Measure S} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def extent {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y) := Real.sqrt (ρ.real Set.univ)

omit [IsFiniteMeasure μ] in
private theorem one_norm (g : Lp ℝ 2 μ) (h : ∀ᵐ s ∂μ, g s = 1) : ‖g‖ = extent μ := by
  rw [← Real.sqrt_sq (norm_nonneg g),← real_inner_self_eq_norm_sq,L2.inner_def,extent]
  congr 1
  calc
    _ = ∫ _ : S, (1:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [h] with s hs
      simp [hs]
    _ = _ := by simp

theorem history_L1 (Q : Lp E 2 μ) : (∫ s, ‖Q s‖ ∂μ) ≤ extent μ * ‖Q‖ := by
  let hf : MemLp (fun _ : S => (1:ℝ)) 2 μ := memLp_const _
  let hg := (Lp.memLp Q).norm
  let f := hf.toLp _
  let g := hg.toLp _
  have he : (∫ s, ‖Q s‖ ∂μ) = ⟪f,g⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with s hs ht
    simp only [f,g,hs,ht]
    simp
  have hn : ‖g‖ = ‖Q‖ := by
    rw [← Real.sqrt_sq (norm_nonneg g),← Real.sqrt_sq (norm_nonneg Q),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp] with s hs
    simp [g,hs]
  rw [he,← hn,← one_norm f hf.coeFn_toLp]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- The joint measurability hypothesis concerns the action on a history,
not continuity of the translations in operator norm. -/
structure Kernel (μ : Measure S) (ν : Measure X) (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  act : X → S → E →L[ℝ] F
  C : ℝ
  nonneg : 0 ≤ C
  bound : ∀ x s q, ‖act x s q‖ ≤ C * ‖q‖
  meas : ∀ Q : Lp E 2 μ, AEStronglyMeasurable
    (fun p : X × S => act p.1 p.2 (Q p.2)) (ν.prod μ)

variable (K : Kernel μ ν E F)

def output (Q : Lp E 2 μ) (x : X) := ∫ s, K.act x s (Q s) ∂μ

theorem joint (Q : Lp E 2 μ) :
    Integrable (fun p : X × S => K.act p.1 p.2 (Q p.2)) (ν.prod μ) := by
  have h := (((Lp.memLp Q).integrable (by norm_num)).norm.comp_snd ν).const_mul K.C
  exact h.mono' (K.meas Q) (Eventually.of_forall fun _ => K.bound _ _ _)

theorem point (Q : Lp E 2 μ) :
    ∀ᵐ x ∂ν, ‖output K Q x‖ ≤ K.C*(extent μ*‖Q‖) := by
  filter_upwards [(joint K Q).prod_right_ae] with x hx
  refine (norm_integral_le_integral_norm _).trans ?_
  have h := ((Lp.memLp Q).integrable (by norm_num)).norm.const_mul K.C
  refine (integral_mono hx.norm h (fun s => K.bound x s (Q s))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (history_L1 _) K.nonneg

theorem squareIntegrable (Q : Lp E 2 μ) : MemLp (output K Q) 2 ν :=
  MemLp.of_bound (joint K Q).integral_prod_left.aestronglyMeasurable _ (point K Q)

def op : Lp E 2 μ →ₗ[ℝ] Lp F 2 ν where
  toFun Q := (squareIntegrable K Q).toLp _
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(squareIntegrable K (P+Q)).coeFn_toLp,
      Lp.coeFn_add ((squareIntegrable K P).toLp _) ((squareIntegrable K Q).toLp _),
      (squareIntegrable K P).coeFn_toLp,(squareIntegrable K Q).coeFn_toLp,
      (joint K P).prod_right_ae,(joint K Q).prod_right_ae] with x h h' hp hq ip iq
    rw [h,h',Pi.add_apply,hp,hq]
    unfold output
    rw [← integral_add ip iq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add P Q] with s hs
    rw [hs,Pi.add_apply,map_add]
  map_smul' a Q := by
    apply Lp.ext
    filter_upwards [(squareIntegrable K (a • Q)).coeFn_toLp,
      Lp.coeFn_smul a ((squareIntegrable K Q).toLp _),
      (squareIntegrable K Q).coeFn_toLp] with x h h' hq
    simp only [RingHom.id_apply,h,h',Pi.smul_apply,hq,output,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul a Q] with s hs
    rw [hs,Pi.smul_apply,map_smul]

theorem estimate (Q : Lp E 2 μ) :
    ‖op K Q‖ ≤ K.C * (extent μ * extent ν) * ‖Q‖ := by
  let hf : MemLp (fun _ : X => (1:ℝ)) 2 ν := memLp_const _
  let f := hf.toLp _
  have h : ‖op K Q‖ ≤ K.C*(extent μ*‖Q‖) * ‖f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(squareIntegrable K Q).coeFn_toLp,hf.coeFn_toLp,point K Q] with x hx he hp
    change ‖(squareIntegrable K Q).toLp _ x‖ ≤ _ * ‖hf.toLp _ x‖
    simpa only [hx,he,norm_one,mul_one] using hp
  rw [one_norm f hf.coeFn_toLp] at h
  exact h.trans_eq (by ring)

def integralMap := (op K).mkContinuous _ (estimate K)

theorem spatial_bound : ‖integralMap K‖ ≤ K.C * (extent μ * extent ν) :=
  (integralMap K).opNorm_le_bound
    (mul_nonneg K.nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (estimate K)

theorem formula (Q : Lp E 2 μ) :
    ∀ᵐ x ∂ν, integralMap K Q x = ∫ s, K.act x s (Q s) ∂μ :=
  (squareIntegrable K Q).coeFn_toLp

theorem pairable (Q : Lp E 2 μ) (Z : Lp F 2 ν) :
    Integrable (fun p : X × S => ⟪Z p.1,K.act p.1 p.2 (Q p.2)⟫) (ν.prod μ) := by
  have hp := ((Lp.memLp Z).integrable (by norm_num)).norm
  have hq := ((Lp.memLp Q).integrable (by norm_num)).norm.const_mul K.C
  apply (hp.mul_prod hq).mono' ((Lp.memLp Z).aestronglyMeasurable.comp_fst.inner (K.meas Q))
  exact Eventually.of_forall fun p =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (K.bound _ _ _) (norm_nonneg _))

variable [CompleteSpace F]

theorem tested (Q : Lp E 2 μ) (Z : Lp F 2 ν) :
    ⟪Z,integralMap K Q⟫ = ∫ x, ∫ s, ⟪Z x,K.act x s (Q s)⟫ ∂μ ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [formula K Q,(joint K Q).prod_right_ae] with x hx hi
  rw [hx]
  exact (integral_inner hi _).symm

variable [CompleteSpace E] (R : Kernel ν μ F E)

theorem assembled_adjoint (h : ∀ x s q z, ⟪z,K.act x s q⟫ = ⟪q,R.act s x z⟫) :
    ContinuousLinearMap.adjoint (integralMap K) = integralMap R := by
  apply ContinuousLinearMap.ext
  intro Z
  apply ext_inner_left ℝ
  intro Q
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm,tested K,tested R]
  have hp : Integrable (Function.uncurry (fun x s => ⟪Z x,K.act x s (Q s)⟫)) (ν.prod μ) :=
    pairable K Q Z
  rw [integral_integral_swap hp]
  simp only [h]

end TriOctagon.History
