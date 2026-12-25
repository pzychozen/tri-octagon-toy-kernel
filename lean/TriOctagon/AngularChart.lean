module

public import TriOctagon.AngularMajorant

/-! The high-degree denominator estimate in Paper F (D1), followed by
the conjugacy equation for the limit of the normalized iterates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Angular
open Filter Topology

theorem high_degree {ι : Type*} [Fintype ι] (w : ι → ℂ) (α : ι → ℕ) (j : ι)
    {η ρ c : ℝ} {d : ℕ} (hr : 0 ≤ ρ) (hc : ρ ≤ c) (hu : c ≤ 1) (hη : c^d < η)
    (hl : η ≤ ‖w j‖) (hw : ∀ i, ‖w i‖ ≤ ρ) (hd : d ≤ ∑ i, α i) :
    0 < η - c^d ∧ η - c^d ≤ ‖(∏ i, w i ^ α i) - w j‖ := by
  have ht : ‖∏ i, w i ^ α i‖ ≤ c^d := by
    rw [norm_prod]
    calc
      _ ≤ ∏ i, c ^ α i := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hw i).trans hc) _
      _ = c ^ ∑ i, α i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ c^d := pow_le_pow_of_le_one (hr.trans hc) hu hd
  rw [norm_sub_rev]
  exact ⟨sub_pos.mpr hη,(sub_le_sub hl ht).trans (norm_sub_norm_le _ _)⟩

/-- Uniformity for the finitely many remaining denominators. The proof
also furnishes an open enlargement in the ambient parameter space. -/
theorem low_degrees {P ι : Type*} [TopologicalSpace P] [Finite ι]
    {A : Set P} (hA : IsCompact A) {f : ι → P → ℂ} (hc : ∀ i, Continuous (f i))
    (hn : ∀ p ∈ A, ∀ i, f i p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U : Set P, IsOpen U ∧ A ⊆ U ∧ ∀ p ∈ U, ∀ i, δ < ‖f i p‖ := by
  have hu : ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ A, ∀ i, t < ‖f i p‖ := by
    apply hA.eventually_forall_of_forall_eventually
    intro p hp
    rw [eventually_all]
    intro i
    exact (continuous_fst.continuousAt.eventually_lt
      ((hc i).norm.comp continuous_snd).continuousAt (norm_pos_iff.mpr (hn p hp i)))
  obtain ⟨δ,hδ,hh⟩ := ((eventually_mem_nhdsWithin.and
    (hu.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0)))).exists)
  refine ⟨δ,hδ,{p | ∀ i, δ < ‖f i p‖},?_,fun p hp => hh p hp,fun _ hp => hp⟩
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i).norm

variable {E P : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem conjugacy {A : Set P} {g b diag : P → E → E} {η q M r : ℝ} {d : ℕ}
    (ha : A.Nonempty) (h : ∀ p ∈ A, Chart (g p) (diag p) (b p) η q M r d)
    (hi : ∀ p ∈ A, ∀ z, diag p (b p z) = z) (hc : ∀ p ∈ A, Continuous (diag p)) :
    ∃ f : P × E → E, TendstoUniformlyOn
      (fun n x => chartStep (g x.1) (b x.1) n x.2) f atTop
      {x : P × E | x.1 ∈ A ∧ ‖x.2‖ ≤ r} ∧
      ∀ p ∈ A, ∀ z : E, ‖z‖ ≤ r → f (p,g p z) = diag p (f (p,z)) := by
  obtain ⟨f,hf⟩ := uniform_chart ha h
  refine ⟨f,hf,?_⟩
  intro p hp z hz
  have he (x : E) (hx : ‖x‖ ≤ r) :
      Tendsto (fun n => chartStep (g p) (b p) n x) atTop (𝓝 (f (p,x))) :=
    hf.tendsto_at (show (p,x) ∈ _ from ⟨hp,hx⟩)
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (he z hz)
  have hs := ((hc p hp).tendsto _).comp ht
  apply tendsto_nhds_unique (he (g p z) (by simpa using (chart_decay (h p hp) hz 1).2))
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,chartStep,Function.iterate_succ_apply' (b p),
    Function.iterate_succ_apply (g p),hi p hp]

end TriOctagon.Angular
