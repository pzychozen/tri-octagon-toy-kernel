module

public import TriOctagon.SlabExistence
public import Mathlib.Analysis.ODE.Gronwall

/-! Uniqueness on each forced interval only needs continuity of the difference
of the two nonlinear terms. The common integrable forcing cancels. -/
@[expose] public section
namespace TriOctagon.Slab
open Set Metric MeasureTheory EnergyFlow Filter Topology
open scoped RealInnerProductSpace Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : ℝ → E → E} {p f g : ℝ → E} {T : ℝ}

theorem unique (h : Regular F) (ht : 0 ≤ T) (x : E)
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T)
    (ha : ∀ t ∈ Icc 0 T, f t = F t (path x f 0 t) + p t)
    (hb : ∀ t ∈ Icc 0 T, g t = F t (path x g 0 t) + p t) :
    EqOn (path x f 0) (path x g 0) (Icc 0 T) := by
  let u := path x f 0
  let v := path x g 0
  have hu : ContinuousOn u (Icc 0 T) := by rw [← uIcc_of_le ht]; exact (path_ac x hf).continuousOn
  have hv : ContinuousOn v (Icc 0 T) := by rw [← uIcc_of_le ht]; exact (path_ac x hg).continuousOn
  let d := fun t => f t - g t
  have eq (t) (hh : t ∈ Icc 0 T) : d t = F t (u t) - F t (v t) := by
    rw [show d t = f t - g t from rfl,ha t hh,hb t hh,add_sub_add_right_eq_sub]
  have hc : ContinuousOn d (Icc 0 T) :=
    ((h.joint.comp_continuousOn (continuousOn_id.prodMk hu)).sub
      (h.joint.comp_continuousOn (continuousOn_id.prodMk hv))).congr eq
  have he (t : ℝ) (hh : t ∈ Icc 0 T) :
      u t - v t = ∫ s in (0:ℝ)..t, d s := by
    have sub : [[(0:ℝ),t]] ⊆ [[(0:ℝ),T]] := by
      rw [uIcc_of_le hh.1,uIcc_of_le ht]; exact Icc_subset_Icc le_rfl hh.2
    simp only [u,v,path,add_sub_add_left_eq_sub,d,intervalIntegral.integral_sub
      (hf.mono_set sub) (hg.mono_set sub)]
  have hd (t : ℝ) (hh : t ∈ Ico (0:ℝ) T) :
      HasDerivWithinAt (fun t => u t-v t) (d t) (Ici t) t := by
    have hm : Icc (0:ℝ) T ∈ 𝓝[≥] t :=
      mem_of_superset (Ico_mem_nhdsGE hh.2) (Ico_subset_Icc_self.trans (Icc_subset_Icc hh.1 le_rfl))
    have hi : IntervalIntegrable d volume 0 t :=
      (hc.mono (Icc_subset_Icc le_rfl hh.2.le)).intervalIntegrable_of_Icc hh.1
    have ht' : t ∈ Icc (0:ℝ) T := Ico_subset_Icc_self hh
    have hm' : Icc (0:ℝ) T ∈ 𝓝[>] t := nhdsWithin_mono t Ioi_subset_Ici_self hm
    have hct : ContinuousWithinAt d (Ioi t) t :=
      (hc t ht').mono_of_mem_nhdsWithin hm'
    have hs : StronglyMeasurableAtFilter d (𝓝[>] t) volume :=
      ⟨_,hm',hc.aestronglyMeasurable measurableSet_Icc⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right hi hs hct).congr_of_eventuallyEq
      (eventually_of_mem hm he) (he t ht')
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) (hu.norm.add hv.norm)
  let R := ‖u m‖ + ‖v m‖ + 1
  obtain ⟨K,_,H⟩ := h.bounded R (by unfold R; positivity)
  have bound (t : ℝ) (hh : t ∈ Ico (0:ℝ) T) :
      ‖d t‖ ≤ K * ‖u t - v t‖ := by
    have hw : t ∈ Icc (0:ℝ) T := Ico_subset_Icc_self hh
    have hs : ‖u t‖ + ‖v t‖ ≤ ‖u m‖ + ‖v m‖ := hmax hw
    have hu' : ‖u t‖ ≤ R := by unfold R; linarith [norm_nonneg (v t)]
    have hv' : ‖v t‖ ≤ R := by unfold R; linarith [norm_nonneg (u t)]
    rw [eq t hw]
    simpa only [dist_eq_norm] using (H t).1.dist_le_mul (u t) hu' (v t) hv'
  have zero : u 0 - v 0 = 0 := by simp [u,v,path]
  exact fun t hh => sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (hu.sub hv) hd zero bound t hh)

theorem delay {t θ h : ℝ} (n : ℕ) (ht : t ≤ (n+1:ℝ)*h) (hθ : h ≤ θ) :
    t-θ ≤ n*h := by nlinarith

theorem matched {body receiver line : ℕ → ℝ} (A B : ℕ → ℝ)
    (h₁ : ∀ n, body (n+1) - body n = A n)
    (h₂ : ∀ n, receiver (n+1) - receiver n = B n)
    (h₃ : ∀ n, line (n+1) - line n = -(A n + B n)) (n : ℕ) :
    body n + receiver n + line n = body 0 + receiver 0 + line 0 := by
  induction n with
  | zero => rfl
  | succ n ih => linarith [h₁ n,h₂ n,h₃ n]

end TriOctagon.Slab
