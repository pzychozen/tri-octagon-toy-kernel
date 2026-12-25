module

public import TriOctagon.PhasePath

/-! The phase response of the native signed channel angle, with one
shared parameter varied at every update, for arbitrary finite n. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real Filter Topology

def moving (f g : Tri) (z : Vec) := cross g f z + cross f g z
def sensitivity (f g : Tri) (φ : ℝ) :=
  1/(1+(-measure f (q φ)/measure f (perp φ))^2) *
  ((-moving f g (q φ)*measure f (perp φ) - -measure f (q φ)*moving f g (perp φ)) /
    measure f (perp φ)^2)

theorem Path.projection {f : ℝ → Tri} {p : Tri} (h : Path f p) (z : Vec) :
    HasDerivAt (fun r => measure (f r) z) (moving (f 0) p z) 0 := by
  have hr (i : Site) : HasDerivAt (fun r => (f r i).re) (p i).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h i)
  have hi (i : Site) : HasDerivAt (fun r => (f r i).im) (p i).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h i)
  have hh (a b : Site) (s : ℝ) := (((hr a).mul (hi b)).sub ((hr b).mul (hi a))).mul_const s
  convert! ((hh 1 2 (z 0)).add (hh 2 0 (z 1))).add (hh 0 1 (z 2)) using 1
  simp only [moving,cross,triple]
  ring

theorem Path.sensitivity {f : ℝ → Tri} {p : Tri} (h : Path f p) (φ : ℝ)
    (hp : measure (f 0) (perp φ) ≠ 0) :
    HasDerivAt (fun r => angle (f r) φ) (PhaseResponse.sensitivity (f 0) p φ) 0 := by
  have he := ((h.projection (q φ)).neg.div (h.projection (perp φ)) hp).arctan
  simpa only [Pi.div_apply,Pi.neg_apply,angle,PhaseResponse.sensitivity] using he

theorem scaled_eq (f g : Tri) (φ : ℝ) {t : ℝ} (ht : t ≠ 0) (hd : measure f (perp φ) ≠ 0) :
    normalized t (measure f (q φ)/t^5) (measure f (perp φ)/t)
      (moving f g (q φ)/t^5) (moving f g (perp φ)/t) = sensitivity f g φ / t^4 := by
  unfold normalized sensitivity
  rw [show -(measure f (q φ)/t^5)/(measure f (perp φ)/t)*t^4 =
    -measure f (q φ)/measure f (perp φ) by field_simp]
  rw [mul_div_assoc]
  congr 1
  field_simp

theorem scaled_value (j p : J) (ha : j.A ≠ 0) (φ : ℝ) :
    normalized 0 ((j.R-j.X*j.D)*weight φ) (j.A*√3)
      ((p.R-p.X*j.D-j.X*p.D)*weight φ) (p.A*√3) = angleChange j p * sin (6*φ) := by
  have hs : (√3 : ℝ) ≠ 0 := by positivity
  simp only [normalized,angleChange,weight,zero_pow (by decide : 4 ≠ 0),mul_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero,div_one,one_mul]
  field_simp

theorem moving_limits {f g : ℝ → Tri} {φ : ℝ} {j p : J} {c d : Common}
    (h : Shape f j c φ) (e : ShapeChange g p d φ) :
    Tendsto (fun t => moving (f t) (g t) (q φ) / t^5)
      (𝓝[≠] 0) (𝓝 ((p.R-p.X*j.D-j.X*p.D)*weight φ)) ∧
    Tendsto (fun t => moving (f t) (g t) (perp φ) / t)
      (𝓝[≠] 0) (𝓝 (p.A*√3)) := by
  have hr : ReJ f 1 j c φ := fun i => (h i).real
  have hi : ImJ f j c φ := fun i => (h i).imag
  have ht : ReJ g 0 p d φ := fun i => (e i).1
  have hu : ImJ g p d φ := fun i => (e i).2
  obtain ⟨_,_,h₂⟩ := mixed_perp ht hi
  obtain ⟨_,_,h₃⟩ := mixed_perp hr hu
  constructor
  · apply fifth_term
    convert (mixed_q ht hi).add (mixed_q hr hu) using 1
    all_goals first | rfl | ring
  · simpa only [one_mul,zero_mul,zero_add,moving] using first_term (h₂.add h₃)

theorem sensitivity_limit {f g : ℝ → Tri} {φ : ℝ} {j p : J} {c d : Common}
    (h : Shape f j c φ) (e : ShapeChange g p d φ) (ha : j.A ≠ 0) :
    Tendsto (fun t => sensitivity (f t) (g t) φ / t^4)
      (𝓝[≠] 0) (𝓝 (angleChange j p * sin (6*φ))) := by
  obtain ⟨hn,_,⟨_,_,hd⟩,_⟩ := h.project
  obtain ⟨hv,hb⟩ := moving_limits h e
  have hD : j.A*√3 ≠ 0 := by positivity
  have hl := normalized_limit (fifth_term hn) (first_term hd) hv hb hD
  rw [scaled_value _ _ ha] at hl
  apply hl.congr'
  filter_upwards [(first_term hd).eventually_ne hD,self_mem_nhdsWithin] with t ht he
  exact scaled_eq (f t) (g t) φ he (by intro hz; apply ht; rw [hz,zero_div])

variable (g ε φ : ℝ) (n : ℕ)

theorem angle_path (ha : 1-3*g ≠ 0) :
    ∀ᶠ t in 𝓝[≠] 0, HasDerivAt (fun r => angle (run g ε φ n t r) φ)
      (sensitivity (base g ε φ n t) (velocity g ε φ n t) φ) 0 := by
  obtain ⟨c,h⟩ := shape g ε φ n
  obtain ⟨_,_,hd⟩ := h.project.2.2.1
  have hD : (jet (1-3*g) ε n).A*√3 ≠ 0 :=
    mul_ne_zero (by rw [(leading _ _ _).2]; exact pow_ne_zero n ha) (by positivity)
  filter_upwards [(first_term hd).eventually_ne hD,
    (native_path g ε φ n).filter_mono nhdsWithin_le_nhds] with t hq ht
  have hn : measure (base g ε φ n t) (perp φ) ≠ 0 := by intro hz; apply hq; rw [hz,zero_div]
  exact ht.sensitivity φ hn

theorem finite_response (ha : 1-3*g ≠ 0) :
    Tendsto (fun t => deriv (fun r => angle (run g ε φ n t r) φ) 0 / t^4)
      (𝓝[≠] 0) (𝓝 (shift (1-3*g) ε n * sin (6*φ))) := by
  obtain ⟨c,h⟩ := shape g ε φ n
  obtain ⟨d,hv⟩ := velocity_shape g ε φ n
  apply (sensitivity_limit h hv (by rw [(leading _ _ _).2]; exact pow_ne_zero n ha)).congr'
  filter_upwards [angle_path g ε φ n ha] with t ht using by rw [ht.deriv]

theorem iterated_limit (h : Range (1-3*g) ε) :
    Tendsto (fun n => limUnder (𝓝[≠] (0:ℝ))
      (fun t => deriv (fun r => angle (run g ε φ n t r) φ) 0 / t^4))
      atTop (𝓝 (Angular.slope (1-3*g) ε * sin (6*φ))) := by
  simp only [(finite_response g ε φ _ (h.r0.trans h.ra).ne').limUnder_eq]
  exact (converges h).mul_const _

end TriOctagon.PhaseResponse
