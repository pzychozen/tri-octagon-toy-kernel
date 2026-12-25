module

public import TriOctagon.PhaseScaleDisk

/-! The limiting fourth coefficient and its phase derivative from the unrestricted native recurrence in the attraction range. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric Asymptotics

def FrequencyLaw {K : Set ℂ} [CompactSpace K] (g ε φ : ℝ) (L : ℂ → C(K,ℂ)) : Prop :=
  fourth (L 0) = ((constantTerm (1-3*g) ε * Real.sin (6*φ) : ℝ) : ℂ) ∧
  HasDerivAt (fun z => fourth (L z)) ((Angular.slope (1-3*g) ε * Real.sin (6*φ) : ℝ) : ℂ) 0 ∧
  (fun z => fourth (L z) -
    (constantTerm (1-3*g) ε + z * Angular.slope (1-3*g) ε : ℂ) * Real.sin (6*φ))
    =O[𝓝 0] (fun z : ℂ => ‖z‖^2)

structure Family (g ε φ r : ℝ) (L : ℂ → C(↥(closedBall (0:ℂ) r),ℂ)) : Prop where
  positive : 0 < r
  parameter : DifferentiableOn ℂ L (ball 0 r)
  seed : ∀ z ∈ ball (0:ℂ) r, DifferentiableOn ℂ (read (L z)) (ball 0 r)
  physical : ∀ t z : ℝ, t ≠ 0 → |t| < r → |z| < r →
    Tendsto (fun n => (angle (run g ε φ n t z) φ:ℂ)) atTop (𝓝 (read (L z) t))
  witness : ∃ T : Tube g ε φ, T.Covers (closedBall 0 r) (ball 0 r) ∧
    TendstoUniformlyOn (fun n => sectionMap (closedBall 0 r) (value g ε φ n)) L atTop (ball 0 r)
  coefficients : FrequencyLaw g ε φ L

theorem of_disk (hr : Range (1-3*g) ε) {r : ℝ} (hp : 0 < r)
    {T : Tube g ε φ} (h : T.Covers (closedBall 0 r) (ball 0 r)) :
    ∃ L : ℂ → C(↥(closedBall (0:ℂ) r),ℂ), Family g ε φ r L := by
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self hp,ball_subset_closedBall⟩
  obtain ⟨L,hL⟩ := h.limit
  have hl := hL.tendstoLocallyUniformlyOn
  refine ⟨L,hp,hl.differentiableOn (Eventually.of_forall (h.parameter isOpen_ball)) isOpen_ball,
    ?_,?_,⟨T,h,hL⟩,?_⟩
  · intro z hz
    exact (w.uniform (hl.tendsto_at hz)).differentiableOn
      (Eventually.of_forall (fun n => h.seed w n z hz)) isOpen_ball
  · intro t z ht hu hv
    have hx : (t:ℂ) ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
      exact hu.le
    have hz : (z:ℂ) ∈ ball (0:ℂ) r := by
      rwa [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    refine ((w.uniform (hl.tendsto_at hz)).tendsto_at
      (show (t:ℂ) ∈ ball (0:ℂ) r by simpa [mem_ball] using hu)).congr' ?_
    exact Eventually.of_forall fun n => h.read_real n hx hz ht
  · exact limit_coefficient hr w isOpen_ball w.zero (h.parameter isOpen_ball)
      (h.seed w) (h.agrees w isOpen_ball w.zero) hl

theorem native_limit (hr : Range (1-3*g) ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : ℝ, ∃ L : ℂ → C(↥(closedBall (0:ℂ) r),ℂ),
      Family g ε φ r L := by
  obtain ⟨r,hp,h⟩ := base_disk hr
  refine ⟨r,hp,?_⟩
  intro φ
  obtain ⟨T,hT⟩ := h φ
  exact of_disk hr hp hT

end TriOctagon.PhaseScale
