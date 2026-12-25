module

public import TriOctagon.Retarded

/-! The shifted test window and the prehistory contribution to WT duality. -/

@[expose] public section
noncomputable section
namespace TriOctagon.History
open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {S X E F : Type*} [MeasurableSpace S] [MeasurableSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {μ : Measure S} {ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (G : Optics μ ν E F)

def testWindow (G : Optics μ ν E F) := Set.Icc (-G.Θ) (G.T-G.δ/G.c)

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem future_support (s : S) (x : X) (z : Time F) :
    project (measurableSet_Icc (a := -G.Θ) (b := G.T-G.δ/G.c)) ((backward G).act s x z) =
      (backward G).act s x z := by
  apply Lp.ext
  have hi : MeasurableSet (testWindow G) := measurableSet_Icc
  filter_upwards [projected hi ((backward G).act s x z),future G x s z] with u hp hu
  change project hi ((backward G).act s x z) u = _
  rw [hp]
  by_cases h : u ∈ testWindow G
  · exact Set.indicator_of_mem h _
  · rw [Set.indicator_of_notMem h,hu]
    split
    next h' =>
      have hd := (delay G x s).2
      exact False.elim (h ⟨by linarith [h'.1,hd.2],by linarith [h'.2,hd.1]⟩)
    next => rfl

theorem adjoint_support (Z : Lp (Time F) 2 ν) :
    ∀ᵐ s ∂μ, ∀ᵐ u : ℝ, u ∉ testWindow G → ContinuousLinearMap.adjoint (observation G) Z s u = 0 := by
  rw [adjoint_formula]
  let R : Time E →L[ℝ] Time E := project (measurableSet_Icc (a := -G.Θ) (b := G.T-G.δ/G.c))
  filter_upwards [formula (backward G) Z,(joint (backward G) Z).prod_right_ae] with s h hs
  have he : R (integralMap (backward G) Z s) = integralMap (backward G) Z s := by
    rw [h,← R.integral_comp_comm hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => future_support G s x (Z x)
  have hi : MeasurableSet (testWindow G) := measurableSet_Icc
  filter_upwards [projected hi (integralMap (backward G) Z s)] with u hu
  intro h'
  have h₀ := congrArg (fun z : Time E => z u) he
  change R (integralMap (backward G) Z s) u = _ at h₀
  rw [show R = (project hi : Time E →L[ℝ] Time E) from rfl,hu,Set.indicator_of_notMem h'] at h₀
  exact h₀.symm

theorem early_window (Z : Lp (Time F) 2 ν) (h : G.T ≤ G.δ/G.c) :
    ∀ᵐ s ∂μ, ∀ᵐ u : ℝ, 0 < u → ContinuousLinearMap.adjoint (observation G) Z s u = 0 := by
  filter_upwards [adjoint_support G Z] with s hs
  filter_upwards [hs] with u hu
  exact fun hp => hu (fun hm => by linarith [hm.2])

omit [CompleteSpace E] in
theorem split_time (q z : Time E) :
    ⟪q,z⟫ = ⟪project (measurableSet_Iio (a := 0)) q,z⟫ +
      ⟪project (measurableSet_Ici (a := 0)) q,z⟫ := by
  have h : project (measurableSet_Iio (a := 0)) q +
      project (measurableSet_Ici (a := 0)) q = q := by
    apply Lp.ext
    have hm : MeasurableSet (Set.Iio (0:ℝ)) := measurableSet_Iio
    have hn : MeasurableSet (Set.Ici (0:ℝ)) := measurableSet_Ici
    filter_upwards [projected hm q,projected hn q,Lp.coeFn_add (project hm q) (project hn q)]
      with u hp hf ha
    rw [ha,Pi.add_apply,hp,hf]
    rcases lt_or_ge u 0 with hu|hu
    · simp [hu,hu.not_ge]
    · simp [hu,hu.not_gt]
  rw [← inner_add_left,h]

/-- The negative-time term is retained even when the entire observed window
ends before the shortest delay. -/
theorem prehistory (Q : Lp (Time E) 2 μ) (Z : Lp (Time F) 2 ν) :
    let W := ContinuousLinearMap.adjoint (observation G) Z
    ⟪Z,observation G Q⟫ =
      (∫ s, ⟪project (measurableSet_Iio (a := 0)) (Q s),W s⟫ ∂μ) +
      (∫ s, ⟪project (measurableSet_Ici (a := 0)) (Q s),W s⟫ ∂μ) := by
  intro W
  have helper {I : Set ℝ} (hi : MeasurableSet I) :
      Integrable (fun s => ⟪project hi (Q s),W s⟫) μ := by
    let R : Time E →L[ℝ] Time E := project hi
    have h := L2.integrable_inner (𝕜 := ℝ) (R.compLp Q) W
    apply h.congr
    filter_upwards [R.coeFn_compLp Q] with s hs
    rw [hs]
  rw [← ContinuousLinearMap.adjoint_inner_left,real_inner_comm,L2.inner_def,
    ← integral_add (helper measurableSet_Iio) (helper measurableSet_Ici)]
  apply integral_congr_ae
  exact Eventually.of_forall fun s => split_time (Q s) (W s)

end TriOctagon.History
