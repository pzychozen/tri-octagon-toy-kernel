module

public import TriOctagon.PhaseScaleSmooth

/-! Two stable coordinates. The real row sum approaches 1−2ε and the shrinking imaginary scale has ratio b. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ} {z : ℂ}

def xc (g ε : ℝ) (p : P) (i : Site) : ℂ :=
  (1-3*(g:ℂ)-2*ε) - ε*(3*p.1.1 i+(p.1.1 i)^2)

def tc (g ε : ℝ) (p : P) (i : Site) : ℂ :=
  -(ε:ℂ)*p.1.2*(p.2.1 i)^2*(1+p.1.1 i) +
  B g ε p i * D g ε p i * dslope Complex.cos 0 (p.1.2*D g ε p i) -
  C g ε p i * Complex.sin (p.1.2*D g ε p i)

theorem ds_identity (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  by_cases h : z = 0
  · simp [h]
  rw [dslope_of_ne f h,slope_def_field,sub_zero,mul_div_cancel₀ _ h]

theorem decomposition (g ε : ℝ) (p : P) (i : Site) :
    Xstep g ε p i = xc g ε p i*p.1.1 i + g*total p.1.1 + tc g ε p i*p.1.2 := by
  have h := ds_identity Complex.cos (p.1.2*D g ε p i)
  rw [Complex.cos_zero] at h
  have he : B g ε p i = 1 + xc g ε p i*p.1.1 i + g*total p.1.1 -
      ε*p.1.2^2*(p.2.1 i)^2*(1+p.1.1 i) := by unfold B scale xc; ring
  unfold Xstep tc
  linear_combination he - B g ε p i*h

def row (g ε : ℝ) (p : P) (i : Site) : ℝ :=
  ‖xc g ε p i‖ + ‖(g:ℂ)‖*3 + ‖tc g ε p i‖

theorem weight (hr : Range (1-3*g) ε) (φ : ℝ) (i : Site) :
    row g ε (origin φ z) i = 1-2*ε := by
  have h : tc g ε (origin φ z) i = 0 := by simp [tc,origin]
  have e : xc g ε (origin φ z) i = ((1-3*g-2*ε:ℝ):ℂ) := by simp [xc,origin]
  rw [row,h,e,Complex.norm_of_nonneg hr.r0.le,Complex.norm_of_nonneg (by linarith [hr.a1]),norm_zero]
  ring

theorem row_cont (g ε φ : ℝ) (i : Site) :
    ContinuousAt (fun p => row g ε p i) (origin φ z) := by
  have hh : Smooth φ z (fun p => dslope Complex.cos 0 (p.1.2*D g ε p i)) :=
    (Complex.analyticAt_cos.dslope 0).contDiffAt.comp _ (ct.mul (cd i))
  have ha : Smooth φ z (fun p => xc g ε p i) := by unfold Smooth xc; fun_prop
  have ht : Smooth φ z (fun p => -(ε:ℂ)*p.1.2*(p.2.1 i)^2*(1+p.1.1 i)) :=
    ((contDiffAt_const.mul ct).mul ((cv i).pow 2)).mul (contDiffAt_const.add (cA i))
  have hm : Smooth φ z (fun p => tc g ε p i) :=
    (ht.add (((cB i).mul (cd i)).mul hh)).sub ((cC i).mul (sn i))
  exact (ha.continuousAt.norm.add continuousAt_const).add hm.continuousAt.norm

theorem bound (g ε : ℝ) (p : P) (i : Site) :
    ‖Xstep g ε p i‖ ≤ row g ε p i * ‖p.1‖ := by
  have h₁ (j : Site) : ‖p.1.1 j‖ ≤ ‖p.1‖ := (norm_le_pi_norm _ _).trans (le_max_left _ _)
  have h₂ : ‖p.1.2‖ ≤ ‖p.1‖ := le_max_right _ _
  have h₃ : ‖total p.1.1‖ ≤ 3*‖p.1‖ := by
    unfold total
    refine (norm_add_le _ _).trans ?_
    linarith only [norm_add_le (p.1.1 0) (p.1.1 1),h₁ 0,h₁ 1,h₁ 2]
  rw [decomposition,row,add_mul,add_mul,mul_assoc ‖(g:ℂ)‖]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h₁ i) (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

theorem stable (hr : Range (1-3*g) ε) (φ : ℝ) (hz : ‖b g (origin φ z)‖ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ p in 𝓝 (origin φ z),
      ‖(step g ε p).1‖ ≤ ρ * ‖p.1‖ := by
  obtain ⟨ρ,hρ,hu⟩ := exists_between (max_lt hz (show 1-2*ε < 1 by linarith [hr.ra]))
  obtain ⟨hb,hx⟩ := max_lt_iff.mp hρ
  have hp := (norm_nonneg _).trans_lt hb
  refine ⟨ρ,hp,hu,?_⟩
  have h : ∀ᶠ p in 𝓝 (origin φ z), ∀ i, row g ε p i < ρ :=
    eventually_all.mpr fun i => (row_cont (z:=z) g ε φ i).eventually (gt_mem_nhds (by simpa only [weight hr] using hx))
  filter_upwards [h,(cb (g:=g) (φ:=φ) (z:=z)).continuousAt.norm.eventually (gt_mem_nhds hb)] with p hc hd
  apply max_le
  · exact (pi_norm_le_iff_of_nonneg (mul_nonneg hp.le (norm_nonneg _))).mpr fun i =>
      (bound g ε p i).trans (mul_le_mul_of_nonneg_right (hc i).le (norm_nonneg _))
  · rw [show (step g ε p).1.2 = b g p*p.1.2 from rfl,norm_mul]
    exact mul_le_mul hd.le (le_max_right _ _) (norm_nonneg _) hp.le

end TriOctagon.PhaseScale
