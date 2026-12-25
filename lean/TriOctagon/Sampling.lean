module

public import TriOctagon.WireRate

/-!
# GM06 C17. Integrating the wire estimate and certifying the sample sign

The static contour signal uses the exact inverse-distance line integral.
All three source centers and their signed launched amplitudes are retained.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Sampling

open Stores Green Real Set MeasureTheory NativeRim NativeDisk MomentLaw Loops
open scoped Interval

abbrev Tangents := Fin 3 → ℝ → V
abbrev Kernel := ℝ → V → V → ℝ → ℝ

def point (R ℓ a : ℝ) (A : Frames) (i : Fin 3) (φ : ℝ) :=
  centerAt R ℓ i + a • (A i).dir φ

def wave (R ℓ a : ℝ) (A : Frames) (u : Tangents) (f : Kernel) (i : Fin 3) (θ φ : ℝ) :=
  f a (point R ℓ a A i φ) (u i φ) θ

def signal (R ℓ a g α : ℝ) (A : Frames) (u : Tangents) (f : Kernel) (θ : ℝ) :=
  ∑ i, g*a*j α i/(4*π) * (∫ φ in (0:ℝ)..2*π, wave R ℓ a A u f i θ φ)

structure Wire (R ℓ a : ℝ) (A : Frames) (u : Tangents) : Prop where
  unit : ∀ i φ, dot (u i φ) (u i φ) = 1
  tangent : ∀ i φ, HasDerivAt (A i).dir (-(u i φ)) φ
  value : ∀ i θ, IntervalIntegrable (wave R ℓ a A u WireRate.trace i θ) volume 0 (2*π)
  rate : ∀ i θ, IntervalIntegrable (wave R ℓ a A u WireRate.slope i θ) volume 0 (2*π)
  curve : ∀ i θ, IntervalIntegrable (wave R ℓ a A u WireRate.curve i θ) volume 0 (2*π)

variable {R ℓ a g α : ℝ} {A : Frames} {u : Tangents}

theorem clearance (hℓ : 0 ≤ ℓ) (ha : 0 < a) (i : Fin 3) (θ φ : ℝ) :
    R-ℓ-2*a ≤ magnitude (WireRate.X a (point R ℓ a A i φ) θ) := by
  have he := NativeRim.clearance (A := A) (R := R) hℓ (t := a) ha.le i θ φ
  rw [abs_of_pos ha, show R-ℓ-a-a = R-ℓ-2*a by ring] at he
  exact he

theorem rates (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hd : 0 < R-ℓ-2*a)
    (h : Wire R ℓ a A u) (θ : ℝ) :
    HasDerivAt (signal R ℓ a g α A u WireRate.trace) (signal R ℓ a g α A u WireRate.slope θ) θ ∧
    HasDerivAt (signal R ℓ a g α A u WireRate.slope) (signal R ℓ a g α A u WireRate.curve θ) θ := by
  have h₁ (i) (t φ : ℝ) := WireRate.bounds ha hd (h.unit i φ) (clearance (A := A) hℓ ha i t φ)
  have h₂ (i) (t φ : ℝ) :=
    WireRate.slopes (hd.trans_le (clearance (A := A) hℓ ha i t φ)) (u i φ)
  constructor
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    exact DiskSource.under (F := wave R ℓ a A u WireRate.trace i)
      (G := wave R ℓ a A u WireRate.slope i) (f := fun _ => a/(R-ℓ-2*a)^2 + 1/(R-ℓ-2*a))
      Filter.univ_mem (by positivity) (fun t _ => h.value i t) (h.rate i θ)
      intervalIntegrable_const (fun φ _ t _ => (h₁ i t φ).1) (fun φ _ t _ => (h₂ i t φ).1)
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    exact DiskSource.under (F := wave R ℓ a A u WireRate.slope i)
      (G := wave R ℓ a A u WireRate.curve i) (f := fun _ => WireRate.limit a (R-ℓ-2*a))
      Filter.univ_mem (by positivity) (fun t _ => h.rate i t) (h.curve i θ)
      intervalIntegrable_const (fun φ _ t _ => (h₁ i t φ).2) (fun φ _ t _ => (h₂ i t φ).2)

theorem curvature (hℓ : 0 ≤ ℓ) (ha : 0 < a) (hg : 0 < g) (hd : 0 < R-ℓ-2*a)
    (h : Wire R ℓ a A u) (θ : ℝ) :
    |signal R ℓ a g α A u WireRate.curve θ| ≤ Contour.curvature g α a (R-ℓ-2*a) := by
  let L := WireRate.limit a (R-ℓ-2*a)
  have he (i) :
      |g*a*j α i/(4*π) * (∫ φ in (0:ℝ)..2*π, wave R ℓ a A u WireRate.curve i θ φ)| ≤
      g*a*|j α i|/2 * L := by
    have hb := DiskSource.row_size (h.curve i θ)
      (fun φ _ => (WireRate.bounds ha hd (h.unit i φ) (clearance hℓ ha i θ φ)).2)
    rw [abs_mul,abs_div,abs_mul,abs_of_pos (mul_pos hg ha),abs_of_pos (by positivity : 0 < 4*π)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by unfold L; field_simp; ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)).trans_eq ?_)
  rw [← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum,weight_sum]
  rfl

theorem within {F D E : ℝ → ℝ} {M : ℝ} (h : ∀ t, HasDerivAt F (D t) t ∧ HasDerivAt D (E t) t)
    (hb : ∀ t, |E t| ≤ M) (t : ℝ) : |iteratedDerivWithin 2 F [[0,2*π]] t| ≤ M := by
  rw [show 2 = 1 + 1 from rfl,iteratedDerivWithin_succ,iteratedDerivWithin_one]
  by_cases ht : t ∈ [[0,2*π]]
  · have hu := uniqueDiffOn_uIcc (by positivity : 0 ≠ 2*π)
    have hd : EqOn (derivWithin F [[0,2*π]]) D [[0,2*π]] :=
      fun x hx => (h x).1.hasDerivWithinAt.derivWithin (hu x hx)
    rw [derivWithin_congr hd (hd ht),(h t).2.hasDerivWithinAt.derivWithin (hu t ht)]
    exact hb t
  · rw [derivWithin_zero_of_notMem_closure (by simpa only [isClosed_uIcc.closure_eq]),abs_zero]
    exact (abs_nonneg _).trans (hb t)

theorem closed (R ℓ a g α : ℝ) (A : Frames) (u : Tangents) :
    signal R ℓ a g α A u WireRate.trace (2*π) =
      signal R ℓ a g α A u WireRate.trace 0 := by
  simp [signal,wave,WireRate.trace,WireRate.K,WireRate.X,ray,WireRate.T]

/-- The curl and line-integral descriptions both refer to the same chart.
The finite source disk expression is required only on the receiving disk. -/
theorem certificate {w : ℝ} {p : Chart} (hg : 0 < g) (hw : 0 < w) (hα : 0 < α)
    (hi : Integrals (100*w) (w*Kc) (w*radius) g α A)
    (hr : Green.Regular p (w*radius))
    (he : ∀ t ∈ Icc 0 (w*radius), ∀ θ ∈ Icc 0 (2*π),
      Green.curl p t θ = DiskBundle.response DiskSource.kernel
        (path (100*w) (w*Kc) A) (w*radius) g (j α) t θ)
    (hc : ContDiffOn ℝ 2 (rim p (w*radius)) [[0,2*π]])
    (h : Wire (100*w) (w*Kc) (w*radius) A u)
    (hf : rim p (w*radius) = signal (100*w) (w*Kc) (w*radius) g α A u WireRate.trace) :
    Contour.sample (rim p (w*radius)) (w*radius) 1024 < 0 := by
  obtain ⟨hl,hu,ha,hb⟩ := ReceiverBound.positive hw
  have hp : 0 < w*radius := by linarith
  have hd : 0 < 100*w-w*Kc-2*(w*radius) := by linarith
  apply NativeRim.sampled hg hw hα hi hr he _ hc
  · rw [hf]
    exact within (rates hl.le hp hd h) (curvature hl.le hp hg hd h)
  · rw [hf]
    exact closed _ _ _ _ _ _ _

def angle (N k : ℕ) := k*(2*π)/N

def recorded (N : ℕ) (b : ℝ) (B : ℕ → V ≃ₗ[ℝ] V) (v : ℕ → V) :=
  2/(b*N) * ∑ k ∈ Finset.range N, dot (WireRate.T (angle N k)) (B k (v k))

/-- For an orthonormal instrument frame its inverse is its transpose.
Exact recovery only needs mutual inverses in this step. -/
theorem reassemble (N : ℕ) (b : ℝ) (B : ℕ → V ≃ₗ[ℝ] V) (f : ℝ → V) :
    recorded N b B (fun k => (B k).symm (f (angle N k))) =
      Contour.sample (fun θ => dot (WireRate.T θ) (f θ)) b N := by
  simp [recorded,Contour.sample,angle]

theorem tolerance {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 < b)
    (B : ℕ → V ≃ₗ[ℝ] V) (v : ℕ → V) (F : ℝ → ℝ) (ε : ℝ)
    (hε : ∀ k ∈ Finset.range N,
      |dot (WireRate.T (angle N k)) (B k (v k)) - F (angle N k)| ≤ ε) :
    |recorded N b B v - Contour.sample F b N| ≤ 2*ε/b := by
  rw [recorded,Contour.sample,← mul_sub,← Finset.sum_sub_distrib,abs_mul,
    abs_of_pos (by positivity : 0 < 2/(b*N))]
  have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hε)
  rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by field_simp)

end TriOctagon.Sampling
