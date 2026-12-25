module

public import TriOctagon.PhaseOrbit
public import TriOctagon.AngularProjection

/-! Cross products at the fifth order, including mixed real/imaginary
terms from one simultaneous sync insertion. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Real Filter Topology

def cross (f g : Tri) (z : Vec) := triple (fun i => (f i).re) (fun i => (g i).im) z
def dM (f : Tri) (z : Vec) := cross (tangent f) f z + cross f (tangent f) z

def ReJ (f : ℝ → Tri) (C : ℝ) (j : J) (c : Common) (φ : ℝ) :=
  ∀ i : Site, EvenJ (fun t => (f t i).re) C (x j c φ i) (u j c φ i)
def ImJ (f : ℝ → Tri) (j : J) (c : Common) (φ : ℝ) :=
  ∀ i : Site, OddJ (fun t => (f t i).im) (y j φ i) (v j c φ i) (w j c φ i)

variable {f g : ℝ → Tri} {C φ : ℝ} {j l : J} {c d : Common}

theorem mixed (hr : ReJ f C j c φ) (hi : ImJ g l d φ) (z : Vec) :
    OddJ (fun t => cross (f t) (g t) z)
      (triple (fun _ => C) (y l φ) z)
      (triple (fun _ => C) (v l d φ) z + triple (x j c φ) (y l φ) z)
      (triple (fun _ => C) (w l d φ) z + triple (x j c φ) (v l d φ) z +
        triple (u j c φ) (y l φ) z) := by
  have h (a b : Site) (r : ℝ) := (((hi b).mul (hr a)).sub ((hi a).mul (hr b))).scale r
  convert ((h 1 2 (z 0)).add (h 2 0 (z 1))).add (h 0 1 (z 2)) using 1
  · funext t; unfold cross triple; ring
  all_goals unfold triple; ring

def weight (φ : ℝ) := -√3*sin (6*φ)/2

theorem mixed_q (hr : ReJ f C j c φ) (hi : ImJ g l d φ) :
    OddJ (fun t => cross (f t) (g t) (q φ)) 0 0 ((C*l.R-j.X*l.D)*weight φ) := by
  have hq := (plane φ).1
  have hy : sum (y l φ) = 0 := by
    unfold sum at *
    unfold y
    linear_combination l.A*hq
  have hv : sum (v l d φ) = 3*l.D*sin (3*φ) := by
    unfold sum at *
    unfold v
    linear_combination d.B*hq
  have hs : spin (s φ) (q φ) = -√3*cos (3*φ) := (spin_q φ).2
  have hw : weight φ = sin (3*φ)*spin (s φ) (q φ) := by
    rw [hs,weight,show 6*φ = 2*(3*φ) by ring,sin_two_mul]
    ring
  convert mixed hr hi (q φ) using 1
  all_goals
    simp only [triple_plane _ _ _ hq,hy,hv,hw]
    simp only [zero_mul, sub_zero, spin,y,w,v,x, sum]
    ring

theorem mixed_perp (hr : ReJ f C j c φ) (hi : ImJ g l d φ) :
    ∃ b e, OddJ (fun t => cross (f t) (g t) (perp φ)) (C*l.A*√3) b e := by
  have hk : triple (fun _ => C) (y l φ) (perp φ) = C*l.A*√3 := by
    rw [← (spin_perp φ).1]
    unfold triple spin y
    ring
  have h := mixed hr hi (perp φ)
  rw [hk] at h
  exact ⟨_,_,h⟩

theorem Shape.project (h : Shape f j c φ) :
    OddJ (fun t => measure (f t) (q φ)) 0 0 ((j.R-j.X*j.D)*weight φ) ∧
    OddJ (fun t => dM (f t) (q φ)) 0 0 (dK j*weight φ) ∧
    (∃ b e, OddJ (fun t => measure (f t) (perp φ)) (j.A*√3) b e) ∧
    (∃ b e, OddJ (fun t => dM (f t) (perp φ)) ((delta j).A*√3) b e) := by
  have hr : ReJ f 1 j c φ := fun i => (h i).real
  have hi : ImJ f j c φ := fun i => (h i).imag
  have ht : ReJ (fun t => tangent (f t)) 0 (delta j) (commonDelta j c) φ :=
    fun i => (h.variation i).1
  have hu : ImJ (fun t => tangent (f t)) (delta j) (commonDelta j c) φ :=
    fun i => (h.variation i).2
  obtain ⟨b,e,h₁⟩ := mixed_perp hr hi
  obtain ⟨b',e',h₂⟩ := mixed_perp ht hi
  obtain ⟨b'',e'',h₃⟩ := mixed_perp hr hu
  refine ⟨?_,?_,⟨b,e,?_⟩,⟨b'+b'',e'+e'',?_⟩⟩
  · simpa only [one_mul,Angular.measure,cross] using mixed_q hr hi
  · convert (mixed_q ht hi).add (mixed_q hr hu) using 1 <;> simp only [dK,dM,add_zero]
    ring
  · simpa only [one_mul,Angular.measure,cross] using h₁
  · simpa only [one_mul,zero_mul,zero_add,dM] using h₂.add h₃

theorem off (p : Tri) : Native.sync 0 p = p := by
  funext i
  simp [Native.sync,Native.kick,Native.turn]

theorem measure_deriv (p : Tri) (z : Vec) :
    HasDerivAt (fun r => measure (Native.sync r p) z) (dM p z) 0 := by
  have hr (i : Site) : HasDerivAt (fun r => (Native.sync r p i).re) (tangent p i).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (sync_derivative p i)
  have hi (i : Site) : HasDerivAt (fun r => (Native.sync r p i).im) (tangent p i).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (sync_derivative p i)
  have hh (a b : Site) (s : ℝ) := (((hr a).mul (hi b)).sub ((hr b).mul (hi a))).mul_const s
  convert! ((hh 1 2 (z 0)).add (hh 2 0 (z 1))).add (hh 0 1 (z 2)) using 1
  simp only [off,dM,cross,triple]
  ring

def slopeAt (p : Tri) (φ : ℝ) :=
  1/(1+(-measure p (q φ)/measure p (perp φ))^2) *
  ((-dM p (q φ)*measure p (perp φ) - -measure p (q φ)*dM p (perp φ)) /
    measure p (perp φ)^2)

theorem angle_deriv (p : Tri) (φ : ℝ) (hp : measure p (perp φ) ≠ 0) :
    HasDerivAt (fun r => angle (Native.sync r p) φ) (slopeAt p φ) 0 := by
  have he := ((measure_deriv p (q φ)).neg.div (measure_deriv p (perp φ))
    (by rw [off]; exact hp)).arctan
  simpa only [off,Pi.div_apply,Pi.neg_apply,angle,slopeAt] using he

end TriOctagon.PhaseResponse
