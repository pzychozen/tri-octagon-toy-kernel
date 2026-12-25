module

public import TriOctagon.NewtonInverse
public import TriOctagon.DecayLaw

/-! # E3–E5 at all points and uniqueness for decaying smooth fields. -/

@[expose] public section
noncomputable section
namespace TriOctagon.NewtonProof
open Stores Decay MeasureTheory FieldWork Filter Topology MomentLaw FrozenFields RadialSource Real Set
open scoped ContDiff

theorem decay {f : Scalar} (hf : cloud f) : Tendsto (N f) (cocompact V) (𝓝 0) := by
  obtain ⟨a,ha⟩ := IsCompact.bddAbove_image (show IsCompact (tsupport f) from hf.2)
    (continuous_norm.continuousOn)
  have hd : Tendsto (fun x : V => ‖x‖ - a) (cocompact V) atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (r+a))]
      with x hx using le_sub_iff_add_le.mpr hx
  refine squeeze_zero_norm' ?_ (hd.const_div_atTop (∫ u, ‖f u‖))
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with x hx
  rw [← integral_div]
  apply norm_integral_le_of_norm_le
    ((hf.1.continuous.integrable_of_hasCompactSupport hf.2).norm.div_const _)
  filter_upwards with u
  by_cases hu : f u = 0
  · simp [hu]
  have hb : ‖u‖ ≤ a := ha (mem_image_of_mem _ (subset_tsupport f hu))
  have he : ‖x‖ - a ≤ magnitude (x-u) :=
    (sub_le_sub_left hb _).trans ((norm_sub_norm_le x u).trans (sup_le _))
  rw [norm_mul,RadialMean.K,Real.norm_eq_abs (1/magnitude (x-u)),abs_of_pos (one_div_pos.mpr (hx.trans_le he)),
    ← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hx he

structure Gravity (G : ℝ) (ρ Φ : Scalar) : Prop where
  regular : ContDiff ℝ ∞ Φ
  vanishes : Tendsto Φ (cocompact V) (𝓝 0)
  law : ∀ x, lap Φ x = 4*π*G*ρ x

structure Magnetic (μ : ℝ) (M H : Vector) : Prop where
  regular : ∀ i, ContDiff ℝ ∞ (comp H i)
  vanishes : ∀ i, Tendsto (comp H i) (cocompact V) (𝓝 0)
  div : ∀ x, BoundCurrent.div H x = 0
  law : ∀ x, curl (fun y => μ⁻¹ • H y - M y) x = 0

theorem gravity_iff {G : ℝ} {ρ Φ : Scalar} (h : cloud ρ) :
    Gravity G ρ Φ ↔ Φ = phi G ρ := by
  have hp : Gravity G ρ (phi G ρ) := by
    refine ⟨contDiff_const.mul (smooth _ h),?_,gravity scalarInverse h G⟩
    simpa only [mul_zero] using! (decay h).const_mul (-G)
  constructor
  · intro g
    exact DecayLaw.unique g.regular hp.regular g.vanishes hp.vanishes
      (fun x => (g.law x).trans (hp.law x).symm)
  · rintro rfl
    exact hp

variable {μ C : ℝ} {M H : Vector}

theorem magnetic_solution (hm : ∀ i, cloud (comp M i)) (hC : 4*π*C ≠ 0) :
    Magnetic (4*π*C) M (B C M) := by
  refine ⟨?_,?_,gauss scalarInverse hm C,no_free_current scalarInverse hm hC⟩
  · intro i
    rw [B,curl_comp]
    have hp := potential_smooth scalarInverse hm C
    exact (d_smooth (hp _) _).sub (d_smooth (hp _) _)
  · intro i
    have ht (a b : Fin 3) : Tendsto (d a (comp (A C M) b)) (cocompact V) (𝓝 0) := by
      rw [A_comp,scale (smooth _ (curl_cloud hm b)),derivative _ (curl_cloud hm b)]
      simpa using (decay (d_cloud (curl_cloud hm b) a)).const_mul C
    rw [B,curl_comp]
    simpa using (ht (i+1) (i+2)).sub (ht (i+2) (i+1))

theorem Magnetic.curl_eq (h : Magnetic μ M H) (hμ : μ ≠ 0) (hm : ∀ i, cloud (comp M i))
    (x : V) : curl H x = μ • curl M x := by
  have ht (i j : Fin 3) : d i (comp (fun y => μ⁻¹ • H y - M y) j) x =
      μ⁻¹*d i (comp H j) x - d i (comp M j) x := by
    have he : comp (fun y => μ⁻¹ • H y - M y) j =
        fun y => μ⁻¹*comp H j y - comp M j y := rfl
    rw [he,d_sub (contDiff_const.mul (h.regular j)) (hm j).1,scale (h.regular j)]
  funext i
  have he := congrFun (h.law x) i
  rw [CurrentPotential.cyclic,ht,ht,Pi.zero_apply] at he
  rw [CurrentPotential.cyclic,Pi.smul_apply,smul_eq_mul,CurrentPotential.cyclic]
  field_simp at he
  linear_combination he

theorem magnetic_iff (hm : ∀ i, cloud (comp M i)) (hμ : μ ≠ 0) :
    Magnetic μ M H ↔ H = B (μ/(4*π)) M := by
  have he : 4*π*(μ/(4*π)) = μ := by field_simp
  have hp := magnetic_solution hm (C:=μ/(4*π)) (by rw [he]; exact hμ)
  rw [he] at hp
  constructor
  · intro h
    exact DecayLaw.magnetic h.regular hp.regular h.vanishes hp.vanishes
      (funext fun x => (h.div x).trans (hp.div x).symm)
      (funext fun x => (h.curl_eq hμ hm x).trans (hp.curl_eq hμ hm x).symm)
  · rintro rfl
    exact hp

theorem sum_cloud {ι : Type*} (s : Finset ι) (f : ι → Scalar) (h : ∀ i, cloud (f i)) :
    cloud (fun x => ∑ i ∈ s, f i x) := by
  refine ⟨ContDiff.sum fun i _ => (h i).1,?_⟩
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport,tsupport,Function.support]
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha,Pi.add_def] using HasCompactSupport.add (h a).2 ih

/-- Apply the field theorem to the actual posed profile dictionary.
There is no separation hypothesis in the field construction itself. -/
theorem ensemble_iff {ι : Type*} (s : Finset ι) (b : ι → PosedSource.Body) (α κ G : ℝ)
    (hμ : μ ≠ 0) (Φ : Scalar) (H : Vector) :
    let ρ := fun x => ∑ a ∈ s, (PosedSource.density (b a) α κ x).1
    let M := BoundCurrent.magnetization s b α κ
    (Gravity G ρ Φ ∧ Magnetic μ M H) ↔ (Φ = phi G ρ ∧ H = B (μ/(4*π)) M) := by
  intro ρ M
  have hρ : cloud ρ := by
    apply sum_cloud s (fun i x => (PosedSource.density (b i) α κ x).1)
    intro i
    obtain ⟨hs,hc,_⟩ := PosedSource.translated (b i).cloud (b i).center
    exact ⟨hs.mul contDiff_const,HasCompactSupport.mul_right hc⟩
  have hm (j : Fin 3) : cloud (comp M j) := by
    apply sum_cloud s (fun i x => (PosedSource.density (b i) α κ x).2 j)
    intro i
    obtain ⟨hs,hc,_⟩ := PosedSource.translated (b i).cloud (b i).center
    exact ⟨hs.mul contDiff_const,HasCompactSupport.mul_right hc⟩
  exact and_congr (gravity_iff hρ) (magnetic_iff hm hμ)

end TriOctagon.NewtonProof
