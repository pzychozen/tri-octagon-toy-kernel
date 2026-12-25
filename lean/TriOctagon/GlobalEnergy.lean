module

public import TriOctagon.EnergyFlow

/-! Two-sided existence and uniqueness in a moving isometric frame. -/
@[expose] public section
namespace TriOctagon.EnergyFlow
open Set Metric Filter Topology
open scoped RealInnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : ℝ → E → E} {u v : ℝ → E} {T : ℝ}

def Solves (F : ℝ → E → E) (u : ℝ → E) (T : ℝ) :=
  ∀ t ∈ Ioo (-T) T, HasDerivAt u (F t (u t)) t

theorem energy (hw : ∀ t x, ⟪x,F t x⟫ = 0) (hs : Solves F u T)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) : ‖u t‖ = ‖u 0‖ := by
  have h0 : (0:ℝ) ∈ Ioo (-T) T := by constructor <;> linarith [ht.1,ht.2]
  have h : ∀ s ∈ Ioo (-T) T, HasDerivAt (fun s => ‖u s‖^2) 0 s := by
    intro s hst
    simpa only [hw,mul_zero] using (hs s hst).norm_sq
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun s => ‖u s‖^2)
    isPreconnected_Ioo (fun a ha => (h a ha).differentiableAt.differentiableWithinAt)
    (fun s hs' => (h s hs').deriv) ht h0
  nlinarith [norm_nonneg (u t),norm_nonneg (u 0)]

theorem uniqueness (h : Law F) (hp : 0 < T) (hu : Solves F u T) (hv : Solves F v T)
    (he : u 0 = v 0) : EqOn u v (Ioo (-T) T) := by
  obtain ⟨K,_,H⟩ := h.localBounds (‖u 0‖+1) (by positivity)
  apply ODE_solution_unique_of_mem_Ioo (s := fun _ => {x | ‖x‖ ≤ ‖u 0‖+1})
    (K := K) (v := F) (fun t _ => (H t).1) ⟨neg_neg_of_pos hp,hp⟩ _ _ he
  · exact fun t ht => ⟨hu t ht,(energy h.work hu ht).le.trans (by linarith)⟩
  · exact fun t ht => ⟨hv t ht,(energy h.work hv ht).le.trans (by rw [he]; linarith)⟩

variable [CompleteSpace E]

theorem interval_solution (h : Law F) (x : E) (hp : 0 < T) :
    ∃ u : ℝ → E, u 0 = x ∧ Solves F u T := by
  let R := ‖x‖ + 1
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨K,L,H⟩ := truncation h hr
  let t₀ : Icc (-T) T := ⟨0,(neg_neg_of_pos hp).le,hp.le⟩
  let a : ℝ≥0 := ⟨(L:ℝ)*T,by positivity⟩
  have pl : IsPicardLindelof (cut F R) t₀ x a 0 L K := by
    refine ⟨fun t _ => (H t).1.lipschitzOnWith, fun y _ => (h.time (cap R y)).continuousOn,
      fun t _ y _ => (H t).2 y, ?_⟩
    simp [a,t₀]
    exact le_rfl
  obtain ⟨u,hu,hd⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change u 0 = x at hu
  have hs : Solves (cut F R) u T :=
    fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨u,hu,fun t ht => ?_⟩
  have hb : ‖u t‖ ≤ R := by rw [energy (zero_work h hr) hs ht,hu]; unfold R; linarith
  simpa only [cut,cap_eq hr hb] using hs t ht

theorem global_solution (h : Law F) (x : E) :
    ∃! u : ℝ → E, u 0 = x ∧ (∀ t, HasDerivAt u (F t (u t)) t) ∧ ∀ t, ‖u t‖ = ‖x‖ := by
  choose f hf hs using fun r : ℝ => interval_solution h x (show 0 < |r|+1 by positivity)
  let u := fun t => f t t
  have hmem (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
    ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have same (r t : ℝ) (ht : t ∈ Ioo (-(|r|+1)) (|r|+1)) : u t = f r t := by
    let m := min (|t|+1) (|r|+1)
    have hb : t ∈ Ioo (-m) m :=
      ⟨by unfold m; rw [neg_lt]; exact lt_min (by linarith [neg_abs_le t]) (by linarith [ht.1]),
       lt_min (hmem t).2 ht.2⟩
    exact uniqueness h (T := m) (by unfold m; positivity)
      (fun s hh => hs t s ⟨(neg_le_neg (min_le_left _ _)).trans_lt hh.1,
        hh.2.trans_le (min_le_left _ _)⟩)
      (fun s hh => hs r s ⟨(neg_le_neg (min_le_right _ _)).trans_lt hh.1,
        hh.2.trans_le (min_le_right _ _)⟩) ((hf t).trans (hf r).symm) hb
  refine ⟨u,⟨hf 0,fun t => ?_, fun t => (energy h.work (hs t) (hmem t)).trans
    (congrArg norm (hf t))⟩,?_⟩
  · exact (hs t t (hmem t)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioo.mem_nhds (hmem t)) (same t))
  · rintro v ⟨hv,hd,_⟩
    funext t
    exact uniqueness h (by positivity) (fun s _ => hd s) (hs t) (hv.trans (hf t).symm) (hmem t)

end TriOctagon.EnergyFlow
