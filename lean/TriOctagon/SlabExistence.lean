module

public import TriOctagon.Forced

/-! The inbound energy budget rules out a first exit before any conservation
of the interconnected system is used. -/
@[expose] public section
namespace TriOctagon.Slab
open Set Metric MeasureTheory EnergyFlow Filter
open scoped RealInnerProductSpace Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : ℝ → E → E} {p : ℝ → E} {T R : ℝ}

theorem first_exit {u : ℝ → ℝ} (hc : ContinuousOn u (Icc 0 T))
    (h0 : u 0 < R) {s : ℝ} (hs : s ∈ Icc 0 T) (hx : R ≤ u s) :
    ∃ t ∈ Icc (0:ℝ) T, u t = R ∧ ∀ r ∈ Icc (0:ℝ) t, u r ≤ R := by
  have witness (z : ℝ) (hz : z ∈ Icc (0:ℝ) T) (he : R ≤ u z) :
      ∃ t ∈ Icc (0:ℝ) z, u t = R :=
    intermediate_value_Icc hz.1 (hc.mono (Icc_subset_Icc le_rfl hz.2)) ⟨h0.le,he⟩
  obtain ⟨a,ha,he⟩ := witness s hs hx
  have hset := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := R))) inter_subset_left
  have hne : (Icc (0:ℝ) T ∩ u ⁻¹' {R}).Nonempty :=
    ⟨a,⟨ha.1,ha.2.trans hs.2⟩,he⟩
  obtain ⟨t,⟨ht,ht'⟩,hm⟩ := hset.exists_isMinOn hne continuousOn_id
  refine ⟨t,ht,ht',fun r hr => ?_⟩
  by_contra! hh
  obtain ⟨v,hv,he'⟩ := witness r ⟨hr.1,hr.2.trans ht.2⟩ hh.le
  have hm' : t ≤ v := hm (a := v) ⟨⟨hv.1,hv.2.trans (hr.2.trans ht.2)⟩,he'⟩
  have : r = v := le_antisymm (hr.2.trans hm') hv.2
  exact hh.ne (this ▸ he'.symm)

theorem forced (h : Regular F) (ht : 0 ≤ T)
    (hp : ∀ t, IntervalIntegrable p volume 0 t) {j : ℝ → ℝ}
    (hj : IntervalIntegrable j volume 0 T) (hj0 : ∀ t, 0 ≤ j t)
    (hpow : ∀ᵐ t, t ∈ Icc 0 T → ∀ y : E, 2*⟪y,F t y + p t⟫ ≤ j t)
    (x : E) :
    ∃ g : ℝ → E, IntervalIntegrable g volume 0 T ∧
      (∀ t ∈ Icc 0 T, g t = F t (path x g 0 t) + p t) ∧
      ∀ t ∈ Icc 0 T, ‖path x g 0 t‖^2 ≤ ‖x‖^2 + ∫ s in (0:ℝ)..t, j s := by
  let J := ∫ s in (0:ℝ)..T, j s
  have hjp : 0 ≤ J := intervalIntegral.integral_nonneg ht (fun t _ => hj0 t)
  let R := ‖x‖ + J + 1
  have hr : 0 < R := by unfold R; positivity
  have hR : ‖x‖^2 + J < R^2 := by
    unfold R
    nlinarith [norm_nonneg x,mul_nonneg (norm_nonneg x) hjp]
  obtain ⟨g,hg,he⟩ := clipped h hr ht hp x
  have bound (t : ℝ) (hu : t ∈ Icc 0 T)
      (hb : ∀ s ∈ Icc (0:ℝ) t, ‖path x g 0 s‖ ≤ R) :
      ‖path x g 0 t‖^2 ≤ ‖x‖^2 + ∫ s in (0:ℝ)..t, j s := by
    have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl hu.2
    have hd : [[(0:ℝ),t]] ⊆ [[(0:ℝ),T]] := by rw [uIcc_of_le hu.1,uIcc_of_le ht]; exact hs
    apply incoming x (hg.mono_set hd) hu.1 (hj.mono_set hd)
    filter_upwards [hpow] with s hpw hst
    have hw := hpw (hs hst) (path x g 0 s)
    rwa [he s (hs hst),cap_eq hr (hb s hst)]
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : ‖path x g 0 s‖ < R := by
    have hc := (path_ac x hg).continuousOn.norm
    rw [uIcc_of_le ht] at hc
    have h0 : ‖path x g 0 0‖ < R := by simp [path,R]; linarith
    by_contra! hm
    obtain ⟨t,hu,hb,hk⟩ := first_exit hc h0 hs hm
    have hd := bound t hu hk
    have hj' : (∫ s in (0:ℝ)..t, j s) ≤ J :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (Eventually.of_forall hj0) hj
    rw [hb] at hd
    linarith
  refine ⟨g,hg,fun t hu => ?_,fun t hu => bound t hu (fun s hs => (hn s ⟨hs.1,hs.2.trans hu.2⟩).le)⟩
  rw [he t hu,cap_eq hr (hn t hu).le]

end TriOctagon.Slab
