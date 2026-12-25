module

public import TriOctagon.ZeroPort
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! WT early activity. Use the characteristic representative of the
preloaded solution and the scalar block of its integrating-factor formula. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Preload
open MeasureTheory Set Filter
open scoped Topology

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
  [MeasurableSpace S] [MeasurableSpace X]
  {μ : Measure S} [μ.IsOpenPosMeasure] {ν : Measure X} [ν.IsOpenPosMeasure]

omit [TopologicalSpace S] [MeasurableSpace S] in
/-- The early carrier estimate follows from uniform continuity at launch. -/
theorem early {p : S → ℝ → ℝ} {P d : ℝ} (hp : 0 < P) (hd : 0 < d)
    (hc : ∀ r > 0, ∃ δ > 0, ∀ s t, 0 ≤ t → t < δ → |p s t-P| < r) :
    ∃ ε ∈ Ioo (0:ℝ) d, ∀ s t, 0 ≤ t → t < ε → P/2 < p s t := by
  obtain ⟨δ,hδ,h⟩ := hc (P/2) (by positivity)
  refine ⟨min δ (d/2),⟨lt_min hδ (by positivity),lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩,?_⟩
  intro s t ht hu
  linarith [(abs_lt.mp (h s t ht (lt_of_lt_of_le hu (min_le_left _ _)))).1]

def arrival (p θ : S → ℝ) (u : ℝ) (s : S) :=
  if θ s ≤ u then p s else 0

theorem reaches {p θ : S → ℝ} {u : ℝ} (hs : Continuous θ)
    (hp : ∀ s, θ s ≤ u → 0 < p s)
    (hi : Integrable (arrival p θ u) μ) {s₀ : S} (he : θ s₀ < u) :
    0 < ∫ s, arrival p θ u s ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun s => ?_) hi).mpr
  · apply Measure.measure_pos_of_mem_nhds μ (x := s₀)
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds he)] with s h
    change arrival p θ u s ≠ 0
    have h' : θ s ≤ u := le_of_lt h
    rw [arrival,ite_eq_left h']
    exact (hp s h').ne'
  · unfold arrival
    split
    · exact (hp s ‹_›).le
    · exact le_rfl

def integrand (μ : Measure S) (θ : S → ℝ) (p : S → ℝ → ℝ)
    (g : S → ℝ) (m t u : ℝ) :=
  Real.exp (-(m*(t-u))) *
    ∫ s, arrival (fun y => g y * p y (u-θ y)) θ u s ∂μ

theorem scalar {θ g : S → ℝ} {p : S → ℝ → ℝ} {m P t d ε : ℝ}
    (hc : Continuous θ) (hg : ∀ s, 0 < g s) (hd : 0 < d) (hmin : ∀ s, d ≤ θ s)
    (hp : 0 < P) (he : ∀ s t, 0 ≤ t → t < ε → P/2 < p s t)
    {s₀ : S} (ht : θ s₀ < t) (hu : t < d+ε)
    (hi : ∀ u ∈ Ioc (0:ℝ) t,
      Integrable (arrival (fun s => g s*p s (u-θ s)) θ u) μ)
    (hint : IntervalIntegrable (integrand μ θ p g m t) volume 0 t) :
    0 < ∫ u in (0:ℝ)..t, integrand μ θ p g m t u := by
  have ht₀ := hd.trans_le (hmin s₀)
  have h₀ := ht₀.trans ht
  have hpos (u : ℝ) (h : u ≤ t) (s : S) (hs : θ s ≤ u) :
      0 < g s*p s (u-θ s) :=
    mul_pos (hg s) (lt_trans (by positivity : 0 < P/2)
      (he _ _ (sub_nonneg.mpr hs) (by linarith [hmin s])))
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ hint]
  · refine ⟨h₀,lt_of_lt_of_le (Measure.measure_pos_of_nonempty_interior volume
      (show (interior (Ioo (θ s₀) t)).Nonempty by
        rw [isOpen_Ioo.interior_eq]; exact nonempty_Ioo.mpr ht)) (measure_mono ?_)⟩
    intro u h
    have h' : u ∈ Ioc (0:ℝ) t := ⟨ht₀.trans h.1,h.2.le⟩
    refine ⟨?_,h'⟩
    exact (mul_pos (Real.exp_pos _) (reaches hc (hpos u h.2.le) (hi u h') h.1)).ne'
  · rw [uIoc_of_le h₀.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u h
    apply mul_nonneg (Real.exp_pos _).le
    apply integral_nonneg
    intro s
    unfold arrival
    split
    · exact (hpos _ h.2 s ‹_›).le
    · exact le_rfl

/-- The stock density includes the scalar square with positive weight.
The vector block may contribute additional nonnegative stock. -/
theorem stock {θ z : X → ℝ} {t : ℝ} {x₀ : X}
    (hc : Continuous θ) (he : θ x₀ < t) (hp : ∀ x, θ x < t → 0 < z x)
    (e : X → ℝ) (hi : Integrable e ν) {β : ℝ} (hb : 0 < β)
    (hl : ∀ x, β/2*(z x)^2 ≤ e x) {L P other : ℝ} (ho : 0 ≤ other)
    (ht : other + (∫ x, e x ∂ν) = L*P^2/2) :
    0 < (∫ x, e x ∂ν) ∧ (∫ x, e x ∂ν) ≤ L*P^2/2 := by
  refine ⟨?_,by linarith⟩
  apply (integral_pos_iff_support_of_nonneg (fun x => le_trans (by positivity) (hl x)) hi).mpr
  apply Measure.measure_pos_of_mem_nhds ν (x := x₀)
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds he)] with x h
  have hz := hp x h
  exact ((show 0 < β/2*z x^2 by positivity).trans_le (hl x)).ne'

/-- The velocity reaching the far end and returning through the same
channel is evaluated at two different retarded times. -/
theorem backward {d ε t θ P κ M a L β δ p ζ r : ℝ}
    (hθ : d ≤ θ) (ht : θ < t/2) (hu : t < 2*d+ε)
    (hP : 0 < P) (hk : 0 < κ) (hm : 0 < M) (ha : 0 < a)
    (hL : 0 < L) (hb : 0 < β) (hc : 0 < δ) (hr : δ ≤ r)
    (he : ε < β*δ^2/(16*a^2*M*L))
    (hp : P/2 < p) (hz : ζ ≤ 4*κ*a*P*L/(β*δ)*(t-θ-d)) :
    0 < t-2*θ ∧ t-2*θ < ε ∧ d < t-θ ∧ t-θ < d+ε ∧
    Real.sqrt 2*(a*Real.sqrt M/r)*ζ - Real.sqrt 2*κ/Real.sqrt M*p <
      -(Real.sqrt 2*κ/Real.sqrt M*P/4) := by
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  have hr' := hc.trans_le hr
  have hi : ζ < κ*P*r/(4*a*M) := by
    refine hz.trans_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_left (show t-θ-d < β*δ^2/(16*a^2*M*L) by linarith) (by positivity)) ?_)
    field_simp
    linarith
  have heff : Real.sqrt 2*(a*Real.sqrt M/r)*ζ < Real.sqrt 2*κ/Real.sqrt M*(P/4) := by
    refine (mul_lt_mul_of_pos_left hi (by positivity : 0 < Real.sqrt 2*(a*Real.sqrt M/r))).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hm.le]
  linarith [mul_lt_mul_of_pos_left hp (by positivity : 0 < Real.sqrt 2*κ/Real.sqrt M)]

theorem active {θ b : X → ℝ} {t : ℝ} {x₀ : X} (hc : Continuous θ)
    (ht : 2*θ x₀ < t) (hn : ∀ x, θ x < t/2 → b x < 0)
    (hi : Integrable (fun x => b x^2) ν) :
    0 < ∫ x, b x^2 ∂ν := by
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi).mpr
  apply Measure.measure_pos_of_mem_nhds ν (x := x₀)
  have h : θ x₀ < t/2 := by linarith
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with x hx
  exact (sq_pos_of_ne_zero (hn x hx).ne).ne'


theorem receiving {θ g : X → S → ℝ} {m : X → ℝ}
    {p : S → ℝ → ℝ} {P t d ε β L other : ℝ}
    (hc : ∀ x, Continuous (θ x)) (hx : ∀ s, Continuous fun x => θ x s)
    (hg : ∀ x s, 0 < g x s) (hd : 0 < d) (hmin : ∀ x s, d ≤ θ x s)
    {x₀ : X} {s₀ : S} (hw : θ x₀ s₀ = d)
    (hp : 0 < P) (he : ∀ s u, 0 ≤ u → u < ε → P/2 < p s u)
    (ht : d < t) (hu : t < d+ε)
    (hi : ∀ x, ∀ u ∈ Ioc (0:ℝ) t,
      Integrable (arrival (fun s => g x s*p s (u-θ x s)) (θ x) u) μ)
    (hint : ∀ x, IntervalIntegrable (integrand μ (θ x) p (g x) (m x) t) volume 0 t)
    (e : X → ℝ) (hi' : Integrable e ν) (hb : 0 < β)
    (hl : ∀ x, β/2*(∫ u in (0:ℝ)..t, integrand μ (θ x) p (g x) (m x) t u)^2 ≤ e x)
    (ho : 0 ≤ other) (h : other + (∫ x, e x ∂ν) = L*P^2/2) :
    0 < (∫ x, e x ∂ν) ∧ (∫ x, e x ∂ν) ≤ L*P^2/2 := by
  apply stock (hx s₀) (x₀ := x₀) (hw.trans_lt ht) _ e hi' hb hl ho h
  exact fun x hx' => scalar (hc x) (hg x) hd (hmin x) hp he hx' hu (hi x) (hint x)

/-- A bound on the norm of a time integral using the local contraction
estimate for the receiver exponential applied to the early forcing. -/
theorem elapsed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d v A : ℝ} (hd : d ≤ v) (f : ℝ → Y) (hf : ∀ t ∈ Ioc d v, ‖f t‖ ≤ A) :
    ‖∫ t in d..v, f t‖ ≤ A*(v-d) := by
  simpa [abs_of_nonneg (sub_nonneg.mpr hd),mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := d) (b := v) (C := A) (f := f)
      (by rw [uIoc_of_le hd]; exact hf)

omit [TopologicalSpace S] [μ.IsOpenPosMeasure] in
/-- The scalar channel of the bounded early arrival contributes at most
4κaP/δ per unit source length before the integrating factor. -/
theorem early_forcing [IsFiniteMeasure μ] {g p : S → ℝ} {κ a P δ : ℝ}
    (hk : 0 < κ) (ha : 0 < a) (hp : 0 < P) (hd : 0 < δ)
    (hg : ∀ s, δ ≤ g s) (h : ∀ s, |p s| ≤ 2*P) :
    |∫ s, 2*κ*a*p s/g s ∂μ| ≤ 4*κ*a*P*μ.real univ/δ := by
  rw [← Real.norm_eq_abs]
  have hbound (s : S) : ‖2*κ*a*p s/g s‖ ≤ 4*κ*a*P/δ := by
    have he := hd.trans_le (hg s)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos he,abs_mul,abs_of_pos (by positivity : 0 < 2*κ*a)]
    refine div_le_div₀ (by positivity) ?_ hd (hg s)
    linarith [mul_le_mul_of_nonneg_left (h s) (show 0 ≤ 2*κ*a by positivity)]
  refine (norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all μ hbound)).trans_eq ?_
  ring

theorem return_energy {θ p ζ r b : X → ℝ} {d ε t P κ M a L β δ : ℝ}
    (hc : Continuous θ) (hmin : ∀ x, d ≤ θ x) {x₀ : X} (hw : θ x₀ = d)
    (ht : 2*d < t) (hu : t < 2*d+ε)
    (hP : 0 < P) (hk : 0 < κ) (hm : 0 < M) (ha : 0 < a)
    (hL : 0 < L) (hb : 0 < β) (hδ : 0 < δ) (hr : ∀ x, δ ≤ r x)
    (he : ε < β*δ^2/(16*a^2*M*L))
    (hp : ∀ x, 0 < t-2*θ x → t-2*θ x < ε → P/2 < p x)
    (hz : ∀ x, d < t-θ x → t-θ x < d+ε → ζ x ≤ 4*κ*a*P*L/(β*δ)*(t-θ x-d))
    (law : ∀ x, θ x < t/2 → b x =
      Real.sqrt 2*(a*Real.sqrt M/r x)*ζ x - Real.sqrt 2*κ/Real.sqrt M*p x)
    (hi : Integrable (fun x => b x^2) ν) : 0 < ∫ x, b x^2 ∂ν := by
  apply active hc (x₀ := x₀) (t := t) (by rwa [hw]) _ hi
  intro x h
  have hθ := hmin x
  have hm' := backward hθ h hu hP hk hm ha hL hb hδ (hr x) he
    (hp x (by linarith) (by linarith)) (hz x (by linarith) (by linarith))
  rw [law x h]
  exact hm'.2.2.2.2.trans (by exact neg_neg_of_pos (by positivity))

end TriOctagon.Preload
