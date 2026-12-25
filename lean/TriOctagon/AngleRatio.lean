module

public import TriOctagon.AngularChart

/-! Paper F Appendix D. Estimate for the normalized angular denominator.
The smallness bounds are chart hypotheses on a common domain. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AngularWindow
open Filter Topology

/-- Factoring out the same slow multiplier in both components is essential.
The remainder has an extra contracting argument *and* one imaginary slot. -/
theorem divide {x w u : ℂ} {M q : ℝ} (n : ℕ) (hw : w ≠ 0)
    (h : ‖x-w*u‖ ≤ M*q^n*‖w‖) :
    ‖x/w-u‖ ≤ M*q^n := by
  rw [div_sub' hw,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr h

/-- Independent extensions across h=0 must be continuous there. -/
theorem remove {f g : ℂ → ℂ} {C : ℝ} (hf : ContinuousAt f 0)
    (hg : ContinuousAt g 0) (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖f z - g z‖ ≤ C) :
    ‖f 0 - g 0‖ ≤ C :=
  le_of_tendsto ((hf.sub hg).norm.mono_left nhdsWithin_le_nhds) h

theorem denominator {d D : ℂ} (h₀ : ‖D-1‖ ≤ 1/4) (hd : ‖d-D‖ ≤ 1/4) :
    3/4 ≤ ‖D‖ ∧ 1/2 ≤ ‖d‖ := by
  have h₁ := norm_sub_norm_le (1:ℂ) D
  rw [norm_one,norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le D d
  rw [norm_sub_rev] at h₂
  constructor <;> linarith

theorem ratio {n d N D : ℂ} {e : ℝ}
    (h₀ : ‖D-1‖ ≤ 1/4) (hs : ‖N‖ ≤ 1/4) (he : e ≤ 1/4)
    (hn : ‖n-N‖ ≤ e) (hd : ‖d-D‖ ≤ e) :
    ‖n/d-N/D‖ ≤ 3*e := by
  obtain ⟨hD,hp⟩ := denominator h₀ (hd.trans he)
  have hz := (norm_nonneg _).trans hn
  have h₁ := norm_pos_iff.mp (by linarith : 0 < ‖D‖)
  have h₂ := norm_pos_iff.mp (by linarith : 0 < ‖d‖)
  have hi : ‖N/D‖ ≤ 1/2 := by
    rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖D‖)]
    linarith
  rw [show n/d-N/D = ((n-N) - (N/D)*(d-D))/d by field_simp; ring,
    norm_div, div_le_iff₀ (by linarith : 0 < ‖d‖)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  nlinarith [mul_le_mul hi hd (norm_nonneg _) (by norm_num)]

variable {P : Type*}
structure Family (P : Type*) where
  domain : Set P
  n : ℕ → P → ℂ
  d : ℕ → P → ℂ
  N : P → ℂ
  D : P → ℂ
  M : ℝ
  q : ℝ
  pos : 0 ≤ q
  small : q < 1
  size : M ≤ 1/4
  initial : ∀ p ∈ domain, ‖N p‖ ≤ 1/4 ∧ ‖D p - 1‖ ≤ 1/4
  numerator : ∀ j p, p ∈ domain → ‖n j p - N p‖ ≤ M*q^j
  divisor : ∀ j p, p ∈ domain → ‖d j p - D p‖ ≤ M*q^j

variable (A : Family P)

theorem small_error (j : ℕ) : A.M * A.q^j ≤ 1/4 :=
  (mul_le_mul_of_nonneg_right A.size (pow_nonneg A.pos j)).trans
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ A.pos A.small.le))

theorem safe (j : ℕ) {p : P} (hp : p ∈ A.domain) :
    1/2 ≤ ‖A.d j p‖ ∧ ‖A.n j p/A.d j p-A.N p/A.D p‖ ≤ 3*(A.M*A.q^j) :=
  ⟨(denominator (A.initial p hp).2 ((A.divisor j p hp).trans (small_error A j))).2,
   ratio (A.initial p hp).2 (A.initial p hp).1 (small_error A j)
     (A.numerator j p hp) (A.divisor j p hp)⟩

theorem uniform :
    TendstoUniformlyOn (fun j p => A.n j p/A.d j p)
      (fun p => A.N p/A.D p) atTop A.domain := by
  have h : Tendsto (fun j : ℕ => 3*(A.M*A.q^j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.pos A.small).const_mul A.M
      |>.const_mul 3
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds he)] with j hj
  intro p hp
  rw [dist_comm,dist_eq_norm]
  exact ((safe A j hp).2).trans_lt hj

theorem jets (B : Family ℂ) (ho : IsOpen B.domain)
    (hn : ∀ j, DifferentiableOn ℂ (B.n j) B.domain)
    (hd : ∀ j, DifferentiableOn ℂ (B.d j) B.domain) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun j => iteratedDeriv k (fun p => B.n j p/B.d j p))
      (iteratedDeriv k (fun p => B.N p/B.D p)) atTop B.domain := by
  apply (Angular.exchange ho _ (uniform B).tendstoLocallyUniformlyOn k).1
  intro j
  exact (hn j).div (hd j) (fun p hp => norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (safe B j hp).1))

end TriOctagon.AngularWindow
