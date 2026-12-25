module

public import TriOctagon.TimeSlices
public import Mathlib.Tactic.Linarith

/-! WT. Delayed observations assembled over finite spatial measures. -/

@[expose] public section
noncomputable section
namespace TriOctagon.History
open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {S X E F : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {μ : Measure S} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Histories are Bochner L² in space with L² time slices. Joint measurability
is an input for the two translated slice actions. It does not require a
pointwise trace functional on the Hilbert space of histories. -/
structure Optics (μ : Measure S) (ν : Measure X) (E F : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] where
  T : ℝ
  Θ : ℝ
  c : ℝ
  δ : ℝ
  a : ℝ
  d : X → S → ℝ
  A : S → E →ₗᵢ[ℝ] F
  duration : 0 < T
  speed : 0 < c
  clearance : 0 < δ
  gain : 0 < a
  away : ∀ x s, δ ≤ d x s
  horizon : ∀ x s, d x s / c ≤ Θ
  forward : ∀ Q : Lp (Time E) 2 μ, AEStronglyMeasurable (fun p : X × S =>
    entry (A p.2).toContinuousLinearMap T (d p.1 p.2/c) (a/d p.1 p.2) (Q p.2)) (ν.prod μ)
  reverse : ∀ Z : Lp (Time F) 2 ν, AEStronglyMeasurable (fun p : S × X =>
    ContinuousLinearMap.adjoint (entry (A p.1).toContinuousLinearMap T (d p.2 p.1/c)
      (a/d p.2 p.1)) (Z p.2)) (μ.prod ν)

variable (G : Optics μ ν E F)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem bounded_entry (x : X) (s : S) (q : Time E) :
    ‖entry (G.A s).toContinuousLinearMap G.T (G.d x s/G.c) (G.a/G.d x s) q‖ ≤
      G.a/G.δ * ‖q‖ := by
  have hd := G.clearance.trans_le (G.away x s)
  have h := div_le_div_of_nonneg_left G.gain.le G.clearance (G.away x s)
  apply (entry_norm _ _ _ _ _).trans
  rw [abs_of_pos (div_pos G.gain hd)]
  exact mul_le_mul h (mul_le_of_le_one_left (norm_nonneg _) (G.A s).norm_toContinuousLinearMap_le)
    (by positivity) (div_pos G.gain G.clearance).le

def direct : Kernel μ ν (Time E) (Time F) where
  act x s := entry (G.A s).toContinuousLinearMap G.T (G.d x s/G.c) (G.a/G.d x s)
  C := G.a/G.δ
  nonneg := (div_pos G.gain G.clearance).le
  bound := bounded_entry G
  meas := G.forward

def backward : Kernel ν μ (Time F) (Time E) where
  act s x := ContinuousLinearMap.adjoint ((direct G).act x s)
  C := G.a/G.δ
  nonneg := (div_pos G.gain G.clearance).le
  bound s x z := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right (((direct G).act x s).opNorm_le_bound
      (direct G).nonneg ((direct G).bound x s)) (norm_nonneg _)
  meas := G.reverse

def observation := integralMap (direct G)

theorem clearance_bound :
    ‖observation G‖ ≤ G.a * Real.sqrt (μ.real Set.univ * ν.real Set.univ) / G.δ := by
  apply (spatial_bound (direct G)).trans_eq
  rw [Real.sqrt_mul (by positivity)]
  change (G.a/G.δ) * (Real.sqrt _ * Real.sqrt _) = _
  ring

theorem adjoint_formula :
    ContinuousLinearMap.adjoint (observation G) = integralMap (backward G) :=
  assembled_adjoint (direct G) (backward G) fun _ _ _ _ =>
    (ContinuousLinearMap.adjoint_inner_left _ _ _).symm.trans (real_inner_comm _ _)

theorem same_norm : ‖integralMap (backward G)‖ = ‖observation G‖ := by
  rw [← adjoint_formula,ContinuousLinearMap.adjoint.norm_map]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem future (x : X) (s : S) (z : Time F) :
    ∀ᵐ u : ℝ, (backward G).act s x z u =
      if u+G.d x s/G.c ∈ Set.Icc 0 G.T then
        (G.a/G.d x s) • ContinuousLinearMap.adjoint (G.A s).toContinuousLinearMap (z (u+G.d x s/G.c))
      else 0 := future_value _ _ _ _ _

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem delay (x : X) (s : S) :
    0 < G.δ/G.c ∧ G.δ/G.c ≤ G.d x s/G.c ∧ G.d x s/G.c ≤ G.Θ :=
  ⟨div_pos G.clearance G.speed,div_le_div_of_nonneg_right (G.away x s) G.speed.le,G.horizon x s⟩

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem entry_causal (x : X) (s : S) (a : ℝ) (P Q : Time E)
    (h : ∀ᵐ u : ℝ, u ∈ Set.Icc (-G.Θ) (a-G.δ/G.c) → P u = Q u) :
    project (measurableSet_Iic (a := a)) ((direct G).act x s P) =
    project (measurableSet_Iic (a := a)) ((direct G).act x s Q) := by
  let θ := G.d x s/G.c
  have hf (R : Time E) : ∀ᵐ t : ℝ, (direct G).act x s R t =
      if t ∈ Set.Icc 0 G.T then (G.a / G.d x s) • G.A s (R (t-θ)) else 0 :=
    entry_value _ _ _ _ _
  apply Lp.ext
  have hi : MeasurableSet (Set.Iic a) := measurableSet_Iic
  filter_upwards [projected hi ((direct G).act x s P),projected hi ((direct G).act x s Q),
    hf P,hf Q,(measurePreserving_sub_right volume θ).quasiMeasurePreserving.ae h]
    with t ht hu hp hq he
  rw [ht,hu]
  by_cases ha : t ∈ Set.Iic a
  · rw [Set.indicator_of_mem ha,Set.indicator_of_mem ha,hp,hq]
    split
    next ht =>
      have hg := (delay G x s).2
      have hi' : t-θ ∈ Set.Icc (-G.Θ) (a-G.δ/G.c) := by
        unfold θ
        exact ⟨by linarith [ht.1,hg.2],sub_le_sub ha hg.1⟩
      rw [he hi']
    next => rfl
  · simp [ha]

theorem causal (a : ℝ) (P Q : Lp (Time E) 2 μ)
    (h : ∀ᵐ s ∂μ, ∀ᵐ u : ℝ, u ∈ Set.Icc (-G.Θ) (a-G.δ/G.c) → P s u = Q s u) :
    ∀ᵐ x ∂ν, ∀ᵐ t : ℝ, t ≤ a → observation G P x t = observation G Q x t := by
  let R : Time F →L[ℝ] Time F := project (measurableSet_Iic (a := a))
  filter_upwards [formula (direct G) P,formula (direct G) Q,
    (joint (direct G) P).prod_right_ae,(joint (direct G) Q).prod_right_ae] with x hp hq ip iq
  have he : R (observation G P x) = R (observation G Q x) := by
    rw [observation,hp,hq,← R.integral_comp_comm ip,← R.integral_comp_comm iq]
    apply integral_congr_ae
    filter_upwards [h] with s hs
    exact entry_causal G x s a (P s) (Q s) hs
  have hi : MeasurableSet (Set.Iic a) := measurableSet_Iic
  filter_upwards [projected hi (observation G P x),projected hi (observation G Q x)] with t ht hu
  intro hta
  simpa only [R,ht,hu,Set.indicator_of_mem (show t ∈ Set.Iic a from hta)] using
    congrArg (fun z : Time F => z t) he

end TriOctagon.History
