module

public import TriOctagon.Historical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! HISTORY §§4,7. Tuning the harmonic and changing well profiles.
No measured coefficient is inferred from a physical law. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Comparison
open Historical Native Real

/-- An independent third-turn shift of one endpoint preserves the pair
interaction at every relative angle precisely at multiples of three. -/
theorem permitted (m : ℤ) :
    (∀ x : ℝ, cos (m*(x + 2*π/3)) = cos (m*x)) ↔ 3 ∣ m := by
  constructor
  · intro h
    have he := h 0
    rw [zero_add,mul_zero,cos_zero,Real.cos_eq_one_iff] at he
    obtain ⟨n,hn⟩ := he
    refine ⟨n,?_⟩
    have hmn : (m:ℝ) = 3*n := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    exact_mod_cast hmn
  · rintro ⟨n,rfl⟩ x
    push_cast
    rw [show 3*(n:ℝ)*(x+2*π/3) = 3*n*x+n*(2*π) by ring,cos_add_int_mul_two_pi]

/-- The same conditional harmonic selection holds for the sine in the kick. -/
theorem permitted_sine (m : ℤ) :
    (∀ x : ℝ, sin (m*(x + 2*π/3)) = sin (m*x)) ↔ 3 ∣ m := by
  constructor
  · intro h
    by_cases hz : m = 0
    · simp [hz]
    have hm : (m:ℝ) ≠ 0 := by exact_mod_cast hz
    apply (permitted m).mp
    intro x
    specialize h (x+(π/2)/m)
    rw [add_right_comm,mul_add,mul_div_cancel₀ _ hm,sin_add_pi_div_two,
      mul_add (m:ℝ) x ((π/2)/m),mul_div_cancel₀ _ hm,sin_add_pi_div_two] at h
    exact h
  · rintro ⟨n,rfl⟩ x
    push_cast
    rw [show 3*(n:ℝ)*(x+2*π/3) = 3*n*x+n*(2*π) by ring,sin_add_int_mul_two_pi]

theorem lowest {m : ℤ} (hm : 0 < m)
    (h : ∀ x : ℝ, sin (m*(x + 2*π/3)) = sin (m*x)) : 3 ≤ m :=
  Int.le_of_dvd hm ((permitted_sine m).mp h)

/-- (6) in a chart with the moving coordinate t listed first and
the other two phases fixed at a,b. The constant pair is included. -/
def energy (A a b t : ℝ) :=
  A * ((1-cos (3*(a-t))) + (1-cos (3*(b-t))) + (1-cos (3*(b-a))))

theorem partial_energy (A a b t : ℝ) :
    HasDerivAt (energy A a b) (-3*A*(sin (3*(a-t)) + sin (3*(b-t)))) t := by
  have D (c : ℝ) := ((((hasDerivAt_id' t).const_sub c).const_mul (3:ℝ)).cos).const_sub (1:ℝ)
  convert (((D a).add (D b)).add_const (1-cos (3*(b-a)))).const_mul A using 1
  · rfl
  · ring

/-- A simultaneous phase gradient step, with no differentiation
through the angle function or the preceding graph stage. -/
theorem kick_factor (v : Tri) (i : Site) (η A : ℝ) :
    -η * deriv (energy A (v (i-1)).arg (v (i+1)).arg) (v i).arg =
      kick (3*η*A) v i := by
  rw [(partial_energy _ _ _ _).deriv,kick,pair,pair]
  ring

def l01 : Wells 3 := fun _ => 1

theorem no_uniform_units (a : Profile) (s : ℝ) :
    (fun i => wells a i / s^2) ≠ l01 := by
  intro h
  by_cases hs : s = 0
  · simpa [l01,hs] using congrFun h 0
  have same : wells a 0 = wells a 2 := by
    apply (div_left_inj₀ (pow_ne_zero 2 hs)).mp
    exact (congrFun h 0).trans (congrFun h 2).symm
  cases a <;> norm_num [wells,show (2:Site) ≠ 0 by decide,show (2:Site) ≠ 1 by decide] at same

/-- Over identical inputs, the pre-phase difference is diagonal. -/
theorem profile_difference (k : Wells 3) (x : Tri) (i : Site) :
    stage k x i - stage l01 x i = (1/20:ℂ)*x i*((k i:ℂ)-1) := by
  unfold stage l01
  push_cast
  ring

theorem support_iff (k : Wells 3) (x : Tri) :
    stage k x = stage l01 x ↔ ∀ i, x i = 0 ∨ k i = 1 := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [← sub_eq_zero,profile_difference]
  norm_num [mul_eq_zero,sub_eq_zero]

end TriOctagon.Comparison
