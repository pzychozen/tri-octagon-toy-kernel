module

public import TriOctagon.PhaseScaleAnalytic
public import TriOctagon.PhaseScaleJoint
public import TriOctagon.PhaseScaleDirection

/-! Paper F §12.3, the compact-band theorem for orientation and analytic limiting angle. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

open PhaseResponse Metric
variable {r : ℝ} {U : Set ℂ}

def Limiting (g ε φ r : ℝ) (U : Set ℂ) (L : ℂ × ℂ → ℂ) :=
  AnalyticOnNhd ℂ L (ball 0 r ×ˢ U) ∧
  ∀ t z : ℝ, 0 < t → t < r → (z:ℂ) ∈ U →
    Tendsto (fun n => (angle (run g ε φ n t z) φ:ℂ)) atTop (𝓝 (L (t,z)))

theorem Tube.Covers.analytic {T : Tube g ε φ} (h : T.Covers (closedBall 0 r) U)
    (hr : 0 < r) (ho : IsOpen U) : ∃ L : ℂ × ℂ → ℂ, Limiting g ε φ r U L := by
  have w : Window (closedBall (0:ℂ) r) (ball 0 r) :=
    ⟨isOpen_ball,mem_ball_self hr,ball_subset_closedBall⟩
  obtain ⟨L,hL⟩ := h.limit
  have hd := hL.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (h.parameter ho)) ho
  have hs (z : ℂ) (hz : z ∈ U) : DifferentiableOn ℂ (read (L z)) (ball 0 r) :=
    (w.uniform (hL.tendsto_at hz)).differentiableOn
      (Eventually.of_forall (fun n => h.seed w n z hz)) isOpen_ball
  refine ⟨_,joint_analytic hr ho hd hs,?_⟩
  intro t z hp ht hz
  have hx : (t:ℂ) ∈ ball (0:ℂ) r := by simpa [mem_ball,abs_of_pos hp] using ht
  refine ((w.uniform (hL.tendsto_at hz)).tendsto_at hx).congr' ?_
  exact Eventually.of_forall fun n => h.read_real n (w.sub hx) hz hp.ne'

/-- The common radius precedes the choice of angle and phase strength.
    Each parameter center has a genuinely analytic extension in both variables. -/
theorem compact_band (hr : Range (1-3*g) ε) {K : Set ℝ} (hk : IsCompact K)
    (hK : StableBand g K) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ z : ℝ, z ∈ K →
      (∃ L : ℂ × ℂ → ℂ, Limiting g ε φ r (ball (z:ℂ) r) L) ∧
      ∀ t : ℝ, 0 < t → t < r →
        (∀ n, chirality (run g ε φ n t z) ≠ 0) ∧
        ∃ v : Vec, sum v = 0 ∧ dot v v = 1 ∧
          Tendsto (fun n => direction (chirality (run g ε φ n t z))) atTop (𝓝 v) := by
  obtain ⟨r,hp,h⟩ := uniform_disk hr hk hK
  refine ⟨r,hp,?_⟩
  intro ψ z hz
  obtain ⟨T,hT⟩ := h ψ z hz
  refine ⟨hT.analytic hp isOpen_ball,?_⟩
  intro t ht hx
  have hm : (t:ℂ) ∈ closedBall (0:ℂ) r := by
    simpa [mem_closedBall,abs_of_pos ht] using hx.le
  exact T.direction_limit (hT _ (mem_ball_self hp) _ hm) ht (hK _ hz).1

theorem Family.analytic {L : ℂ → C(Disc r,ℂ)} (h : Family g ε φ r L) :
    Limiting g ε φ r (ball 0 r) (fun w => read (L w.2) w.1) := by
  refine ⟨joint_analytic h.positive isOpen_ball h.parameter h.seed,?_⟩
  intro t z hp ht hz
  exact h.physical t z hp.ne' (by rwa [abs_of_pos hp]) (by simpa [mem_ball] using hz)

end TriOctagon.PhaseScale
