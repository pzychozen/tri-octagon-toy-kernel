module

public import TriOctagon.PhaseTransport
public import TriOctagon.AngularExchange

/-! Differentiate the finite Taylor coefficients. The linear-in-strength
update is used only for differentiation at zero. It prescribes no
higher-order dynamics. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology Asymptotics

structure Velocity (f : ℝ → J) (d : J) : Prop where
  A : HasDerivAt (fun r => (f r).A) d.A 0
  X : HasDerivAt (fun r => (f r).X) d.X 0
  D : HasDerivAt (fun r => (f r).D) d.D 0
  E : HasDerivAt (fun r => (f r).E) d.E 0
  R : HasDerivAt (fun r => (f r).R) d.R 0

variable {f : ℝ → J} {p : J} {a ε : ℝ}

theorem Velocity.evolve (h : Velocity f p) (a ε : ℝ) :
    Velocity (fun r => amplitude a ε (f r)) (amplitudeChange a ε (f 0) p) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  constructor
  · exact h₁.const_mul a
  · convert! (h₂.const_mul (a-2*ε)).sub ((h₁.pow 2).const_mul (ε*k)) using 1
    simp only [amplitudeChange]
    ring
  · convert! h₃.sub (((((h₁.mul h₂).const_mul 2).div_const 3).add
      (((h₁.pow 3).const_mul k).div_const 3)).const_mul ε) using 1
    all_goals first
      | (funext t; simp only [amplitude,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply]; ring)
      | (simp only [amplitudeChange]; ring)
  · convert! (h₄.const_mul (a-2*ε)).sub (((((h₂.pow 2).const_mul (6*k)).add
      ((h₁.mul h₃).const_mul 2)).add (((h₁.pow 2).mul h₂).div_const 3)).const_mul ε) using 1
    all_goals first
      | (funext t; simp only [amplitude,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply]; ring)
      | (simp only [amplitudeChange,Pi.pow_apply]; ring)
  · convert! (h₅.const_mul a).sub ((((((h₂.mul h₃).const_mul 2).add
      (((h₁.const_mul (2*k)).mul h₄))).add ((h₁.mul (h₂.pow 2)).div_const 3)).add
      ((((h₁.pow 2).const_mul (3*k)).mul h₃))).const_mul ε) using 1
    all_goals first
      | (funext t; simp only [amplitude,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.pow_apply]; ring)
      | (simp only [amplitudeChange,Pi.pow_apply]; ring)

def linear (r : ℝ) (j : J) : J := ⟨r*j.C,r*j.X,r*j.E,r*j.A,r*j.D,r*j.R⟩

theorem Velocity.insert (h : Velocity f p) (j : J) :
    Velocity (fun r => addJ (f r) (linear r j)) (addJ p j) := by
  have hs (b : ℝ) : HasDerivAt (fun r : ℝ => r*b) b 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const b
  exact ⟨h.A.add (hs _),h.X.add (hs _),h.D.add (hs _),h.E.add (hs _),h.R.add (hs _)⟩

def coefficient (j : J) := (j.R-j.X*j.D)/(2*j.A)

theorem Velocity.coefficient (h : Velocity f p) (ha : (f 0).A ≠ 0) :
    HasDerivAt (fun r => PhaseResponse.coefficient (f r)) (angleChange (f 0) p) 0 := by
  have hn : 2 * (f 0).A ≠ 0 := by positivity
  convert! (h.R.sub (h.X.mul h.D)).div (h.A.const_mul 2) hn using 1
  simp only [angleChange,Pi.sub_apply,Pi.mul_apply]
  field_simp
  ring

def formal (a ε r : ℝ) : ℕ → J
  | 0 => init
  | n+1 => addJ (amplitude a ε (formal a ε r n)) (linear r (delta (jet a ε (n+1))))

theorem unperturbed (a ε : ℝ) (n : ℕ) : formal a ε 0 n = jet a ε n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [formal,ih,amplitude_step]
    simp [addJ,linear]

theorem response_derivative (a ε : ℝ) (n : ℕ) :
    Velocity (fun r => formal a ε r n) (change a ε n) := by
  induction n with
  | zero => exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _,hasDerivAt_const _ _,
      hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | succ n ih =>
    have he := (ih.evolve a ε).insert (delta (jet a ε (n+1)))
    rw [unperturbed] at he
    exact he

theorem derivative {a : ℝ} (ha : a ≠ 0) (ε : ℝ) (n : ℕ) :
    HasDerivAt (fun r => coefficient (formal a ε r n)) (shift a ε n) 0 := by
  have he := (response_derivative a ε n).coefficient
    (by rw [unperturbed,(leading _ _ _).2]; exact pow_ne_zero n ha)
  rw [unperturbed] at he
  exact he

theorem phase_limit (h : Range a ε) :
    Tendsto (fun n => deriv (fun r => coefficient (formal a ε r n)) 0)
      atTop (𝓝 (slope a ε)) := by
  simp only [(derivative (h.r0.trans h.ra).ne' ε _).deriv]
  exact converges h

theorem exchange (h : Range a ε)
    {U : Set ℂ} (ho : IsOpen U) (h₀ : 0 ∈ U) {C : ℕ → ℂ → ℂ} {c : ℂ → ℂ}
    (hd : ∀ n, DifferentiableOn ℂ (C n) U)
    (hu : TendstoLocallyUniformlyOn C c atTop U)
    (hc : ∀ n, C n 0 = κ a ε n)
    (hb : ∀ n, deriv (C n) 0 = deriv (fun r => coefficient (formal a ε r n)) 0) :
    c 0 = constantTerm a ε ∧ deriv c 0 = slope a ε ∧
    (fun t => c t - (constantTerm a ε + t * slope a ε : ℂ))
      =O[𝓝 0] (fun t : ℂ => ‖t‖^2) := by
  exact perturbation h (variation (h.r0.trans h.ra).ne' ε) ho h₀ hd hu hc
    fun n => (hb n).trans (by rw [(derivative (h.r0.trans h.ra).ne' ε n).deriv])

end TriOctagon.PhaseResponse
