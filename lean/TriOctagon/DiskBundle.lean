module

public import TriOctagon.DiskSource

/-!
# GM06 C05. Any finite family of equal-radius source disks

The receiver rays share a center. Their unit velocities vary as a linear
combination of cosine and sine, so the averaged first derivative cancels.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.DiskBundle

open Green DiskSource Stores MeasureTheory Real Set

variable {ι : Type} [Fintype ι]

def response (f : Path → ℝ → Polar) (P : ι → ℝ → Path) (a g : ℝ) (j : ι → ℝ) (t θ : ℝ) :=
  ∑ i, g*j i/(4*π) * disk a (f (P i θ) t)

def M (g a δ : ℝ) (j : ι → ℝ) := 6*g*a^2*(∑ i, |j i|)/δ^5

structure Bundle (P : ι → ℝ → Path) (a b d δ : ℝ) (U : Set ℝ) : Prop where
  center : ∀ i θ, (P i θ).start = (P i 0).start
  normal : ∀ i θ, (P i θ).normal = (P i 0).normal
  test : ∀ i θ, (P i θ).test = (P i 0).test
  turn : ∀ i θ, (P i θ).v = cos θ • (P i 0).v + sin θ • (P i (π/2)).v
  cover : Icc 0 b ⊆ U
  chart : ∀ i θ, Domain (P i θ) a U d
  clear : ∀ i θ, ∀ t ∈ Icc 0 b, ∀ r ∈ Icc 0 a, ∀ φ ∈ Icc 0 (2*π),
    δ ≤ MomentLaw.magnitude (loc (P i θ) t r φ)

variable {P : ι → ℝ → Path} {a b d δ g : ℝ} {U : Set ℝ}

theorem center (h : Bundle P a b d δ U) (j : ι → ℝ) (θ : ℝ) :
    response kernel P a g j 0 θ = response kernel P a g j 0 0 := by
  unfold response
  apply Finset.sum_congr rfl
  intro i _
  have he : kernel (P i θ) 0 = kernel (P i 0) 0 := by
    funext r φ
    simp only [kernel,loc,h.center i θ,h.normal i θ,h.test i θ,zero_smul]
  rw [he]

private theorem combine {F G : Polar} (ha : 0 < a) (h : Good a F) (k : Good a G) (u v : ℝ) :
    disk a (fun r θ => u*F r θ + v*G r θ) = u*disk a F + v*disk a G := by
  have he : disk a (fun r θ => u*F r θ + v*G r θ) =
      ∫ r in (0:ℝ)..a, u*(r*(∫ θ in (0:ℝ)..2*π, F r θ)) +
        v*(r*(∫ θ in (0:ℝ)..2*π, G r θ)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Icc 0 a := by simpa [uIcc_of_le ha.le] using hr
    rw [intervalIntegral.integral_add ((h.row r hr').const_mul u) ((k.row r hr').const_mul v),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    ring
  rw [he,intervalIntegral.integral_add (h.radial.const_mul u) (k.radial.const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,disk,disk]

theorem tangent (h : Bundle P a b d δ U) (ha : 0 < a) (hb : 0 < b) (j : ι → ℝ) (θ : ℝ) :
    response slope P a g j 0 θ =
      DiskAverage.tilt (response slope P a g j 0 0) (response slope P a g j 0 (π/2)) θ := by
  unfold DiskAverage.tilt response
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht : (0:ℝ) ∈ U := h.cover ⟨le_rfl,hb.le⟩
  have he : slope (P i θ) 0 = fun r φ =>
      cos θ*slope (P i 0) 0 r φ + sin θ*slope (P i (π/2)) 0 r φ := by
    funext r φ
    simp only [DiskSource.slope,loc,zero_smul,add_zero,h.center i θ,h.normal i θ,h.test i θ,
      h.center i (π/2),h.normal i (π/2),h.test i (π/2),h.turn i θ]
    unfold NewtonKernel.first
    have hue (x y z : V) : dot x (cos θ • y + sin θ • z) =
        cos θ * dot x y + sin θ * dot x z := by
      simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [hue,Forces.dot_add,Forces.dot_add]
    simp only [Forces.dot_scale]
    ring
  rw [he,combine ha ((h.chart i 0).slopes 0 ht) ((h.chart i (π/2)).slopes 0 ht)]
  ring

theorem field_bound (h : Bundle P a b d δ U) (hg : 0 < g) (ha : 0 < a) (hδ : 0 < δ)
    (j : ι → ℝ) (θ : ℝ) {t : ℝ} (ht : t ∈ Icc 0 b) :
    |response curve P a g j t θ| ≤ M g a δ j := by
  rw [response, M,Finset.mul_sum,Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    disk_curvature ha (h.chart i θ) (h.cover ht) hδ (h.clear i θ t ht) g (j i) hg)

theorem estimate (h : Bundle P a b d δ U) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ)
    (j : ι → ℝ) (hi : Good b (response kernel P a g j)) :
    |average b (response kernel P a g j) - response kernel P a g j 0 0| ≤
      3*g*a^2*b^2*(∑ i, |j i|)/(2*δ^5) := by
  have hr : DiskAverage.Regular (response kernel P a g j) (response slope P a g j)
      (response curve P a g j) b (response kernel P a g j 0 0) (response slope P a g j 0 0)
      (response slope P a g j 0 (π/2)) (M g a δ j) := by
    refine ⟨fun θ _ => center h j θ,fun θ _ => tangent h ha hb j θ,?_,?_,
      fun θ _ _ ht => field_bound h hg ha hδ j θ ht,hi.row,hi.radial⟩
    · intro θ _ t ht
      exact HasDerivAt.fun_sum fun i _ =>
        (disk_derivatives ha (h.chart i θ) (h.cover ht)).1.const_mul _
    · intro θ _ t ht
      exact HasDerivAt.fun_sum fun i _ =>
        (disk_derivatives ha (h.chart i θ) (h.cover ht)).2.const_mul _
  exact (DiskAverage.average_bound hr hb).trans_eq (by unfold M; ring)

end TriOctagon.DiskBundle
