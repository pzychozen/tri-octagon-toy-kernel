module

public import TriOctagon.PhaseScaleStep

/-! Every transformed real orbit in the common neighborhood realizes the native signed angle at every update. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseScale
open Angular Filter Topology

variable {g ε φ : ℝ}

theorem measure_rotation {c : ℂ} (hc : ‖c‖ = 1) (x : Tri) (y : Vec) :
    measure (Symmetry.rotate c x) y = measure x y := by
  have e : c.re*c.re + c.im*c.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hc,one_pow]
  unfold Angular.measure triple
  simp only [Symmetry.rotate,Complex.mul_re,Complex.mul_im]
  have h := congrArg (fun r => measure x y * r) e
  unfold Angular.measure triple at h
  linear_combination h

theorem RealInput.projection {p : P} (h : RealInput p) (v : Vec) :
    (measure (decode p) v:ℂ) = p.1.2*project p v := by
  have hx (i : Site) : ((decode p i).re:ℂ) = 1+p.1.1 i :=
    (Fixed.one.add (h.x i)).pairX (h.t.mul (h.v i))
  have hy (i : Site) : ((decode p i).im:ℂ) = p.1.2*p.2.1 i :=
    (Fixed.one.add (h.x i)).pairY (h.t.mul (h.v i))
  unfold Angular.measure triple
  push_cast
  simp only [hx,hy,project,det]
  ring

theorem RealInput.readout {p : P} (h : RealInput p) (ht : p.1.2 ≠ 0)
    {c : ℂ} (hc : ‖c‖ = 1) (φ : ℝ) :
    (angle (Symmetry.rotate c (decode p)) φ : ℂ) = observe φ p := by
  rw [angle,measure_rotation hc,measure_rotation hc,Complex.ofReal_arctan,Complex.ofReal_div,
    Complex.ofReal_neg,h.projection,h.projection,← mul_neg,mul_div_mul_left _ _ ht]
  rfl

theorem decode_enter (φ t z : ℝ) : decode (enter φ (↑t,↑z)) = seed t φ := by
  funext i
  apply Complex.ext <;> simp [decode,enter,origin,seed]

theorem Tube.real_path (T : Tube g ε φ) {t z : ℝ} (hw : ((t:ℂ),(z:ℂ)) ∈ T.domain)
    (ht : t ≠ 0) (n : ℕ) :
    let p := path g ε φ n ((t:ℂ),(z:ℂ))
    RealInput p ∧ p.1.2 ≠ 0 ∧ p.2.2 = ↑z ∧
      ∃ c : ℂ, ‖c‖ = 1 ∧ PhaseResponse.run g ε φ n t z = Symmetry.rotate c (decode p) := by
  induction n with
  | zero =>
    refine ⟨RealInput.start φ t z,Complex.ofReal_ne_zero.mpr ht,rfl,1,norm_one,?_⟩
    change seed t φ = Symmetry.rotate 1 (decode (enter φ (↑t,↑z)))
    rw [decode_enter]
    funext i
    simp [Symmetry.rotate]
  | succ n ih =>
    rw [advance]
    let p := path g ε φ n ((t:ℂ),(z:ℂ))
    obtain ⟨hi,hp,hz,c,hc,he⟩ := ih
    obtain ⟨_,_,hb,hn,_⟩ := T.valid p (T.stays hw n)
    refine ⟨hi.next,mul_ne_zero hb hp,hz,c*shift g p,by rw [norm_mul,hc,hi.unit,one_mul],?_⟩
    have hh : PhaseResponse.run g ε φ (n+1) t z =
        Native.step ε g z 1 (PhaseResponse.run g ε φ n t z) := Function.iterate_succ_apply' _ n _
    have hr : Native.step ε g z 1 (decode p) = Symmetry.rotate (shift g p) (decode (step g ε p)) := by
      have h : p.2.2.re = z := by rw [show p.2.2 = ↑z from hz]; rfl
      exact h ▸ hi.transport hb hn
    rw [hh,he,Symmetry.step_rotate _ _ _ _ _ hc (hi.regular hn),hr]
    funext i
    simp [Symmetry.rotate,mul_assoc,p]

theorem Tube.real_angle (T : Tube g ε φ) {t z : ℝ} (hw : ((t:ℂ),(z:ℂ)) ∈ T.domain)
    (ht : t ≠ 0) (n : ℕ) :
    value g ε φ n ((t:ℂ),(z:ℂ)) = (angle (PhaseResponse.run g ε φ n t z) φ : ℂ) := by
  obtain ⟨h,hu,_,c,hc,he⟩ := T.real_path hw ht n
  rw [he,h.readout hu hc]
  rfl

end TriOctagon.PhaseScale
