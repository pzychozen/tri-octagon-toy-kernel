module

public import TriOctagon.PhaseDifferential
public import TriOctagon.PhaseAngle

/-! The λ derivative at zero of an entire n-step native path. All
updates use the same λ, and the derivative starts at the zero state. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PhaseResponse
open Angular Filter Topology

def run (g ε φ : ℝ) (n : ℕ) (t r : ℝ) :=
  (Native.step ε g r 1)^[n] (seed t φ)

def velocity (g ε φ : ℝ) : ℕ → ℝ → Tri
  | 0 => fun _ => 0
  | n+1 => fun t => push g ε (base g ε φ n t) (velocity g ε φ n t) +
      tangent (base g ε φ (n+1) t)

variable (g ε φ : ℝ)

theorem base_next (n : ℕ) (t : ℝ) :
    base g ε φ (n+1) t = Native.pre ε g 1 (base g ε φ n t) := by
  rw [base,Function.iterate_succ_apply',Native.step,off,base]

theorem ready (n : ℕ) : ∀ᶠ t in 𝓝 0, ∀ i, base g ε φ n t i ≠ 0 := by
  obtain ⟨c,h⟩ := shape g ε φ n
  rw [Filter.eventually_all]
  exact fun i => (h i).phase.ne

theorem native_path (n : ℕ) :
    ∀ᶠ t in 𝓝 0, Path (run g ε φ n t) (velocity g ε φ n t) := by
  induction n with
  | zero => exact Eventually.of_forall fun t i => hasDerivAt_const 0 (seed t φ i)
  | succ n ih =>
    filter_upwards [ih,ready g ε φ (n+1)] with t hp hn
    rw [base_next] at hn
    have h := (hp.pre g ε).sync hn
    simp only [velocity,base_next g ε φ n]
    have he : run g ε φ (n+1) t =
        fun r => Native.sync r (Native.pre ε g 1 (run g ε φ n t r)) := by
      funext r
      rw [run,Function.iterate_succ_apply',Native.step,run]
    rw [he]
    exact h

theorem velocity_shape (n : ℕ) :
    ∃ d, ShapeChange (velocity g ε φ n) (change (1-3*g) ε n) d φ := by
  induction n with
  | zero =>
    refine ⟨⟨0,0,0,0,0,0⟩,fun i => ?_⟩
    simp only [velocity,change,baseline,x,u,y,v,w,zero_mul,add_zero,Pi.zero_apply,
      Complex.zero_re,Complex.zero_im]
    exact ⟨EvenJ.const 0,⟨_,EvenJ.const 0,by simp⟩⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := shape g ε φ n
    obtain ⟨e,he⟩ := shape g ε φ (n+1)
    obtain ⟨d,hd⟩ := ih
    obtain ⟨l,hl⟩ := hc.push hd g ε
    rw [velocity,change]
    exact ⟨_,hl.plus he.variation⟩

end TriOctagon.PhaseResponse
