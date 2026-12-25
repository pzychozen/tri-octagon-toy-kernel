module

public import TriOctagon.ABCInvert
public import TriOctagon.D1Implicit

/-! Implicit continuation at the exact ABC onset. The affine slice at
zero identifies the state derivative without any patch data. -/
@[expose] public section
noncomputable section
namespace TriOctagon.ABC
open FlipArithmetic Filter Topology
open Strip (V)

variable {u : U}

theorem onset_kernel (hu : Host u) {R : ℝ → V → V} (h0 : R 0 = limiting u)
    (hd : DifferentiableAt ℝ (D1.pack R) (0,m2 u))
    (v : ℝ × V) (h : fderiv ℝ (D1.pack R) (0,m2 u) v = 0) : v = 0 := by
  have hp : HasDerivAt (fun t : ℝ => ((0:ℝ),m2 u) + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add ((0:ℝ),m2 u))
  have hz := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  rw [h] at hz
  have h₁ : v.1 = 0 := by
    have he := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 hz
    have hf : HasDerivAt (fun t : ℝ => 0 + t • v.1) v.1 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v.1
    exact hf.unique he
  have hy : HasDerivAt (fun t : ℝ => limiting u (m2 u + t • v.2)) 0 0 := by
    have he := (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 hz
    simpa [D1.pack,Function.comp_def,h₁,h0] using he
  have hm : HasDerivAt (fun t : ℝ => limiting u (m2 u + t • v.2))
      (limiting u (m2 u + v.2) - limiting u (m2 u)) 0 := by
    simp only [limiting_affine]
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const
      (limiting u (m2 u + v.2) - limiting u (m2 u))).const_add (limiting u (m2 u)))
  have hs := limiting_injective hu (sub_eq_zero.mp (hm.unique hy))
  exact Prod.ext h₁ (add_left_cancel (hs.trans (add_zero _).symm))

theorem germ_ift_of_order (hu : Host u) {R : ℝ → V → V} (h0 : R 0 = limiting u)
    {n : WithTop ENat} (hn : 1 ≤ n)
    (hr : ContDiffAt ℝ n (fun p : ℝ × V => R p.1 p.2) (0,m2 u)) :
    ∃ f : ℝ → V, f 0 = m2 u ∧ ContDiffAt ℝ n f 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), R t (f t) = 0) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),m2 u), R p.1 p.2 = 0 → f p.1 = p.2 := by
  have hn' := (lt_of_lt_of_le (by simp : (0:WithTop ENat) < 1) hn).ne'
  have ha : ContDiffAt ℝ n (D1.pack R) (0,m2 u) := ContDiffAt.prodMk (by fun_prop) hr
  let L := fderiv ℝ (D1.pack R) (0,m2 u)
  have hi : Function.Injective L.toLinearMap :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (onset_kernel hu h0 (ha.differentiableAt hn')))
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (D1.pack R) (e : (ℝ × V) →L[ℝ] (ℝ × V)) (0,m2 u) :=
    (ha.differentiableAt hn').hasFDerivAt
  let F := ha.localInverse hd hn'
  have he : D1.pack R (0,m2 u) = (0,0) := Prod.ext rfl (by
    change R 0 (m2 u) = 0
    rw [h0,solved hu])
  have hf : F (0,0) = (0,m2 u) :=
    (congrArg F he.symm).trans (ha.localInverse_apply_image hd hn')
  have hs : ContDiffAt ℝ n F (0,0) := he ▸ ha.to_localInverse hd hn'
  have hw : ∀ᶠ z in 𝓝 ((0:ℝ),(0:V)), D1.pack R (F z) = z := by
    rw [← he]
    exact (ha.hasStrictFDerivAt hd hn').eventually_right_inverse
  refine ⟨fun t => (F (t,0)).2,congrArg Prod.snd hf,?_,?_,?_⟩
  · exact (hs.comp 0 (f:=fun t => (t,0)) (by fun_prop)).snd
  · have ht : Tendsto (fun t => (t,(0:V))) (𝓝 (0:ℝ)) (𝓝 (0,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hw] with t ht'
    have h₁ : (F (t,0)).1 = t := congrArg Prod.fst ht'
    have h₂ : R (F (t,0)).1 (F (t,0)).2 = 0 := congrArg Prod.snd ht'
    rw [h₁] at h₂
    exact h₂
  · filter_upwards [(ha.hasStrictFDerivAt hd hn').eventually_left_inverse] with p hp
    intro hb
    have h : F (D1.pack R p) = p := hp
    rw [D1.pack,hb] at h
    exact congrArg Prod.snd h

theorem germ_ift (hu : Host u) {R : ℝ → V → V} (h0 : R 0 = limiting u)
    (hr : ContDiffAt ℝ 1 (fun p : ℝ × V => R p.1 p.2) (0,m2 u)) :
    ∃ f : ℝ → V, f 0 = m2 u ∧ ContDiffAt ℝ 1 f 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), R t (f t) = 0) ∧
      ∀ᶠ p in 𝓝 ((0:ℝ),m2 u), R p.1 p.2 = 0 → f p.1 = p.2 :=
  germ_ift_of_order hu h0 le_rfl hr

end TriOctagon.ABC
