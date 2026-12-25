module

public import TriOctagon.AngularExchange

/-! Extracting the h coefficient is continuous on analytic slices
with the compact sup norm, and commutes with parameter differentiation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Filter Topology

variable {K V : Set ℂ} [CompactSpace K]

open Classical in
def read (f : C(K, ℂ)) (t : ℂ) : ℂ :=
  if h : t ∈ K then f ⟨t,h⟩ else 0

omit [CompactSpace K] in
theorem read_apply (f : C(K, ℂ)) {t : ℂ} (ht : t ∈ K) : read f t = f ⟨t,ht⟩ := by
  simp [read,ht]

def fourth (f : C(K, ℂ)) := iteratedDeriv 4 (read f) 0 / 24

structure Window (K V : Set ℂ) : Prop where
  opened : IsOpen V
  zero : 0 ∈ V
  sub : V ⊆ K

variable {I : Type} {l : Filter I} {F : I → C(K, ℂ)} {f : C(K, ℂ)}

theorem Window.uniform (w : Window K V) (h : Tendsto F l (𝓝 f)) :
    TendstoLocallyUniformlyOn (fun n => read (F n)) (read f) l V := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn z hz
  rw [read_apply _ (w.sub hz),read_apply _ (w.sub hz),dist_comm,dist_eq_norm]
  rw [dist_eq_norm] at hn
  exact lt_of_le_of_lt ((F n-f).norm_coe_le_norm ⟨z,w.sub hz⟩) hn

theorem Window.transfer (w : Window K V) (h : Tendsto F l (𝓝 f))
    (hd : ∀ᶠ n in l, DifferentiableOn ℂ (read (F n)) V) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv m (read (F n)))
      (iteratedDeriv m (read f)) l V ∧
    ∀ᶠ n in l, DifferentiableOn ℂ (iteratedDeriv m (read (F n))) V := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using And.intro (w.uniform h) hd
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.deriv ih.2 w.opened,ih.2.mono fun _ he => he.deriv w.opened⟩

theorem Window.extract (w : Window K V) (h : Tendsto F l (𝓝 f))
    (hd : ∀ᶠ n in l, DifferentiableOn ℂ (read (F n)) V) :
    Tendsto (fun n => fourth (F n)) l (𝓝 (fourth f)) :=
  ((w.transfer h hd 4).1.tendsto_at w.zero).div_const _

omit [CompactSpace K] in
theorem read_slope (f g : C(K, ℂ)) (r : ℂ) :
    read (r • (f - g)) = r • (read f - read g) := by
  funext t
  by_cases ht : t ∈ K <;> simp [read,ht]

theorem Window.differentiate (w : Window K V) {P : ℂ → C(K, ℂ)} {r : ℂ}
    (h : HasDerivAt P f r)
    (hd : ∀ᶠ z in 𝓝 r, DifferentiableOn ℂ (read (P z)) V) :
    HasDerivAt (fun z => fourth (P z)) (fourth f) r ∧ DifferentiableOn ℂ (read f) V := by
  have hc := h.tendsto_slope_zero
  have he : ∀ᶠ z in 𝓝[≠] 0, DifferentiableOn ℂ (read (P (r+z))) V := by
    have ht : Tendsto (fun z : ℂ => r+z) (𝓝[≠] 0) (𝓝 r) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℂ)) tendsto_id).const_add r
    exact ht.eventually hd
  have hs : ∀ᶠ z in 𝓝[≠] 0, DifferentiableOn ℂ (read (z⁻¹ • (P (r+z) - P r))) V := by
    filter_upwards [he] with z hz
    rw [read_slope]
    exact (hz.sub hd.self_of_nhds).const_smul _
  refine ⟨?_,(w.uniform hc).differentiableOn hs w.opened⟩
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply (w.extract hc hs).congr'
  filter_upwards [he] with z hz
  have h₀ := w.opened.mem_nhds w.zero
  have h₁ : ContDiffAt ℂ 4 (read (P (r+z))) 0 := (hz.analyticAt h₀).contDiffAt
  have h₂ : ContDiffAt ℂ 4 (read (P r)) 0 := (hd.self_of_nhds.analyticAt h₀).contDiffAt
  have h₃ : ContDiffAt ℂ 4 (read (P (r+z)) - read (P r)) 0 := h₁.sub h₂
  rw [fourth,read_slope,iteratedDeriv_const_smul h₃,iteratedDeriv_sub h₁ h₂]
  simp only [fourth,smul_eq_mul]
  ring

end TriOctagon.PhaseResponse
