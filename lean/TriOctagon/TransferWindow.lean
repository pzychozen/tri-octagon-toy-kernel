module

public import TriOctagon.NativeCredit
public import TriOctagon.Concentration

/-!
# A common strong-path input for CREDIT and CAP

The variables are in comparison angle s = ωκt. The injected profile map
already contains 1/ω. The measured output map has its original scale.
The skew terms are specified only along the two strong paths.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.TransferWindow

open Real Set AngularResidual
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Path (E H : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  V : ℝ → E
  ref : ℝ → E
  L : ℝ → E
  Lref : ℝ → E
  propagation : ℝ → E
  F : ℝ → H
  B : H →ₗ[ℝ] E
  Y : E →ₗ[ℝ] H
  κ : ℝ
  u : ℝ
  y : ℝ
  J : ℝ
  M : ℝ
  a : ℝ
  hk : 0 < κ
  hu : 0 ≤ u
  hy : 0 ≤ y
  hj : 0 ≤ J
  hm : 0 ≤ M
  ha : 0 ≤ a
  empty : V 0 = 0
  init : ref 0 = 0
  port : ∀ f, ‖B f‖ ≤ u*‖f‖
  output : ∀ v, ‖Y v‖ ≤ y*‖v‖
  strong : ∀ s, HasDerivAt V (L s + B (F s)) s
  reference : ∀ s, HasDerivAt ref (Lref s + B (F 0) - propagation s) s
  regular : Differentiable ℝ F
  skew : ∀ s ∈ Icc 0 (2*π), ⟪V s,L s⟫ = 0
  pair : ∀ s ∈ Icc 0 (2*π), ⟪V s-ref s,L s-Lref s⟫ = 0
  maximum : ∀ s ∈ Icc 0 (2*π), ‖F s‖ ≤ M
  jacobian : ∀ s ∈ Icc 0 (2*π), ‖deriv F s‖ ≤ J/κ^2*‖Y (V s)‖
  wave : ∀ s ∈ Icc 0 (2*π), ‖propagation s‖ ≤ a/κ*|sin s|

variable (p : Path E H) {s : ℝ}

def A := p.J*p.y*p.u*p.M/2

theorem positive : 0 ≤ A p := by
  have := p.hj
  have := p.hy
  have := p.hu
  have := p.hm
  unfold A
  positivity

theorem external (hs : s ∈ Icc 0 (2*π)) : ‖p.V s‖ ≤ p.u*p.M*s := by
  have ht (t : ℝ) : HasDerivAt (fun t => p.u*p.M*t) (p.u*p.M) t := by
    simpa using (hasDerivAt_id' t).const_mul (p.u*p.M)
  have h : ‖p.V s‖ ≤ p.u*p.M*s - p.u*p.M*0 := by
    refine Episode.forced (F := fun t => p.u*p.M*t) (B := fun _ => p.u*p.M)
      hs.1 p.empty p.strong ht (fun _ _ => mul_nonneg p.hu p.hm) ?_
    intro t h
    have h' : t ∈ Icc 0 (2*π) := ⟨h.1,h.2.trans hs.2⟩
    exact (Episode.cancellation _ _ _ (p.skew t h')).trans
      (mul_le_mul_of_nonneg_left ((p.port _).trans
        (mul_le_mul_of_nonneg_left (p.maximum t h') p.hu)) (norm_nonneg _))
  simpa using h

theorem measured (hs : s ∈ Icc 0 (2*π)) : ‖p.Y (p.V s)‖ ≤ p.y*(p.u*p.M*s) :=
  (p.output _).trans (mul_le_mul_of_nonneg_left (external p hs) p.hy)

theorem drift (hs : s ∈ Icc 0 (2*π)) :
    ‖p.F s - p.F 0‖ ≤ A p*s^2/p.κ^2 := by
  have ht (t : ℝ) : HasDerivAt (fun t => A p*t^2/p.κ^2) (2*A p*t/p.κ^2) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (A p)).div_const (p.κ^2) using 1
    ring
  have hv (t : ℝ) : HasDerivAt (fun r => p.F r - p.F 0) (deriv p.F t) t :=
    (p.regular t).hasDerivAt.sub_const _
  have h : ‖p.F s-p.F 0‖ ≤ A p*s^2/p.κ^2 - A p*0^2/p.κ^2 := by
    refine Episode.forced (F := fun t => A p*t^2/p.κ^2) (B := fun t => 2*A p*t/p.κ^2)
      hs.1 (by simp) hv ht (fun t h => by have := positive p; have := h.1; positivity) ?_
    intro t h
    have h' : t ∈ Icc 0 (2*π) := ⟨h.1,h.2.trans hs.2⟩
    apply (real_inner_le_norm _ _).trans
    refine mul_le_mul_of_nonneg_left ((p.jacobian t h').trans ?_) (norm_nonneg _)
    apply (mul_le_mul_of_nonneg_left (measured p h') (div_nonneg p.hj (sq_nonneg _))).trans_eq
    unfold A
    ring
  simpa using h

def window : Window E p.a (p.u*A p) p.κ where
  v s := p.V s - p.ref s
  d s := (p.L s - p.Lref s) + (p.B (p.F s-p.F 0) + p.propagation s)
  ha := p.ha
  hb := mul_nonneg p.hu (positive p)
  hk := p.hk
  empty := by rw [p.empty,p.init,sub_zero]
  strong s := by
    convert (p.strong s).sub (p.reference s) using 1
    rw [map_sub]
    abel
  residual s hs := by
    apply (Episode.cancellation _ _ _ (p.pair s hs)).trans
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    refine add_le_add ?_ (p.wave s hs)
    exact ((p.port _).trans (mul_le_mul_of_nonneg_left (drift p hs) p.hu)).trans_eq (by ring)

def witnessAngle := 3*π/2

def critical (D : ℝ) := NativeCredit.threshold (3*p.a*p.y*‖p.F 0‖)
  (A p*witnessAngle^2 * (p.y*(p.u*p.M*witnessAngle)) +
    p.u*A p*witnessAngle^3/3*p.y*‖p.F 0‖) D

theorem credit {D : ℝ} (hD : 0 < D) (hk : critical p D ≤ p.κ)
    (href : ⟪p.F 0,p.Y (p.ref witnessAngle)⟫ = -D) :
    ⟪p.F witnessAngle,p.Y (p.V witnessAngle)⟫ ≤ -D/2 := by
  have ht : witnessAngle ∈ Icc 0 (2*π) :=
    ⟨by unfold witnessAngle; positivity,by unfold witnessAngle; linarith [pi_pos]⟩
  have he : ‖p.Y (p.V witnessAngle)-p.Y (p.ref witnessAngle)‖ ≤
      p.y*‖(window p).v witnessAngle‖ := by
    rw [← map_sub]
    exact p.output _
  exact NativeCredit.witness (window p) _ _ _ _ hD p.hy href
    (drift p ht) (measured p ht) he hk

open Concentration

theorem transfer (S : Account E) (hs : S.U = p.V)
    {q L : ℝ} (hq : 0 < q) (hu : q ≤ 1/5) (hl : 0 < L)
    (hk : sufficient p.a (p.u*A p) q L ≤ p.κ)
    (hc : ∀ s, S.C.read (p.ref s) = L*|sin s|)
    (hr : ∀ s, S.R.read (p.ref s) = L*(1-cos s)) :
    0 < receiver S π ∧ 0 < out S π ∧
    receiver S π / out S π ∈ Icc (80/81) 1 ∧
    (S.H (2*π) - S.H π) / out S π ∈ Icc (80/81) 1 ∧
    receiver S (2*π) / receiver S π ∈ Icc 0 (1/81) ∧
    4*S.scale*L*(L-ε p.a (p.u*A p) p.κ) ≤ S.H (2*π) - S.H π := by
  refine certificate S (window p) hq hu hl hk p.ref (fun s => by rw [hs]; rfl) ?_ ?_ ?_
  · simp [hc]
  · rw [hr,cos_pi]; ring
  have h := S.split (p.ref (2*π))
  simp [hc,hr] at h
  exact h

/-- Convert the angular constants back to the published unscaled ones.
Here r = √m and d = √d in the paper's notation for the two profile norms. -/
theorem coefficients (η k R α c r d ω D : ℝ)
    (hu : p.u = r/ω) (hy : p.y = r) (hj : p.J = η^2*k^2*R^2/(2*α*ω))
    (ha : p.a = c*d*‖p.F 0‖/ω^2) :
    let T := 3*π/(2*ω)
    let S := 2*π/ω
    let A₀ := η^2*k^2*R^2*r^2*p.M/(4*α)
    let C₁ := 3*c*(r*d)*‖p.F 0‖^2/ω^2
    let C₂ := r^2*A₀*T^3*(p.M+‖p.F 0‖/3)
    let B₁ := 4*c*d*‖p.F 0‖/ω^2
    let B₂ := r*A₀*S^3/3
    A p = A₀/ω^2 ∧
    critical p D = NativeCredit.threshold C₁ C₂ D ∧
    ε p.a (p.u*A p) p.κ = B₁/p.κ + B₂/p.κ^2 := by
  simp only [A,critical,ε,witnessAngle,hu,hy,hj,ha,div_eq_mul_inv,mul_inv_rev]
  refine ⟨by ring,?_,by ring⟩
  congr 1 <;> ring

theorem same_path {D η T n r q : ℝ} {P N U W : ℝ → ℝ}
    (hD : 0 < D) (hk : critical p D ≤ p.κ)
    (href : ⟪p.F 0,p.Y (p.ref witnessAngle)⟫ = -D)
    (hη : 0 < η) (hT : 0 < T) (hn : 0 < n) (hr : 0 < r) (hq : 0 < q)
    (h₁ : Filter.Tendsto (fun t => P t / t^1) (nhdsWithin 0 (Ioi 0)) (nhds n))
    (h₂ : Filter.Tendsto (fun t => U t / t^4) (nhdsWithin 0 (Ioi 0)) (nhds r))
    (h₃ : Filter.Tendsto (fun t => W t / t^3) (nhdsWithin 0 (Ioi 0)) (nhds q))
    (hP : ContinuousAt P (T/p.κ)) (hN : ∀ s, HasDerivAt N (-P s) s)
    (hconvert : P (T/p.κ) = η^2/p.κ * ⟪p.F witnessAngle,p.Y (p.V witnessAngle)⟫) :
    (∀ᶠ s in nhdsWithin (0:ℝ) (Ioi 0), s < T/p.κ/4 ∧ 0 < P s ∧ 0 < U s ∧ 0 < W s) ∧
    P (T/p.κ) ≤ -(η^2*D/p.κ)/2 ∧
    ∃ ρ ∈ Ioo 0 (T/p.κ/4), (∀ s ∈ Icc (T/p.κ-ρ) (T/p.κ+ρ), P s ≤ -(η^2*D/p.κ)/4) ∧
      (η^2*D/p.κ)*ρ/2 ≤ N (T/p.κ+ρ) - N (T/p.κ-ρ) :=
  NativeCredit.same_path hη hD p.hk hT hn hr hq h₁ h₂ h₃ hP hN hconvert (credit p hD hk href)

end TriOctagon.TransferWindow
