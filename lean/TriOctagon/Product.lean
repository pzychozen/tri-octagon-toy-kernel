module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Ring

/-!
# Atlas 08, fixed SRG product and named extraction

Coordinates use two helicity-major blocks of three. Time is an iteration
count of a fixed linear product. This optional preparation is separate from
the native evolution.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Product
open scoped ComplexConjugate

abbrev H := Fin 2 → ℂ
abbrev C3 := Fin 3 → ℂ
abbrev Six := Fin 2 → C3

def overlap (b x : H) := conj (b 0) * x 0 + conj (b 1) * x 1

def extract (b : H) (ψ : Six) : C3 :=
  conj (b 0) • ψ 0 + conj (b 1) • ψ 1

/-- First apply A to each block, then mix blocks by B at each channel. -/
def transfer (A : C3 →ₗ[ℂ] C3) (B : H →ₗ[ℂ] H) (ψ : Six) : Six :=
  fun h k => B (fun j => A (ψ j) k) h

def IsUnitary (B : H →ₗ[ℂ] H) := ∀ x y, overlap (B x) (B y) = overlap x y

def Eigenbra (B : H →ₗ[ℂ] H) (χ : H) (μ : ℂ) :=
  ∀ y, overlap χ (B y) = μ * overlap χ y

variable {A : C3 →ₗ[ℂ] C3} {B : H →ₗ[ℂ] H} {χ : H} {μ : ℂ}

theorem overlap_left (s : ℂ) (x y : H) : overlap (s • x) y = conj s * overlap x y := by
  simp [overlap]
  ring

/-- The eigenvalue on the bra is μ, with no second conjugation. -/
theorem bra_of_unitary (hb : IsUnitary B) (he : B χ = μ • χ)
    (hu : Complex.normSq μ = 1) : Eigenbra B χ μ := by
  intro y
  rw [← hb χ y, he, overlap_left, ← mul_assoc, Complex.mul_conj, hu, Complex.ofReal_one, one_mul]

theorem one_step (A : C3 →ₗ[ℂ] C3) (h : Eigenbra B χ μ) (ψ : Six) :
    extract χ (transfer A B ψ) = μ • A (extract χ ψ) := by
  funext k
  have eq := h (fun j => A (ψ j) k)
  simpa only [extract, transfer, overlap, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] using eq

/-- Equality at every input, including states which are not simple tensors. -/
theorem extraction (A : C3 →ₗ[ℂ] C3) (h : Eigenbra B χ μ) (n : ℕ) (ψ : Six) :
    extract χ ((transfer A B)^[n] ψ) = μ^n • (A : C3 → C3)^[n] (extract χ ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', one_step A h, ih, map_smul, smul_smul, pow_succ',
      Function.iterate_succ_apply']

def prepare (gain : ℂ) (x : H) (f : C3) : Six := fun j => (gain * x j) • f

theorem prepared_overlap (gain : ℂ) (x χ : H) (f : C3) :
    extract χ (prepare gain x f) = (gain * overlap χ x) • f := by
  unfold extract prepare overlap
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

theorem scale_iterate (A : C3 →ₗ[ℂ] C3) (n : ℕ) (s : ℂ) (f : C3) :
    (A : C3 → C3)^[n] (s • f) = s • (A : C3 → C3)^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']

theorem prepared_extraction (A : C3 →ₗ[ℂ] C3) (h : Eigenbra B χ μ)
    (n : ℕ) (gain : ℂ) (x : H) (f : C3) :
    extract χ ((transfer A B)^[n] (prepare gain x f)) =
      (gain * overlap χ x * μ^n) • (A : C3 → C3)^[n] f := by
  rw [extraction A h, prepared_overlap, scale_iterate, smul_smul, mul_comm (μ^n)]

/-- Adopt the three weighted Fourier shifts of the source operator A = RZC. -/
structure FourierCycle (A : C3 →ₗ[ℂ] C3) (q r c : ℂ) (f₀ f₁ f₂ : C3) : Prop where
  first : A f₀ = q • f₁
  second : A f₁ = (q*c) • f₂
  third : A f₂ = (r*c) • f₀

def cycleGain (q r c : ℂ) := r*q^2*c^2
variable {q r c : ℂ} {f₀ f₁ f₂ : C3}

theorem three_steps (hc : FourierCycle A q r c f₀ f₁ f₂) :
    (A : C3 → C3)^[3] f₀ = cycleGain q r c • f₀ := by
  change A (A (A f₀)) = _
  rw [hc.first, map_smul, map_smul, hc.second, map_smul, hc.third, smul_smul, smul_smul]
  unfold cycleGain
  congr 1
  ring

theorem cycles (hc : FourierCycle A q r c f₀ f₁ f₂) (m : ℕ) :
    (A : C3 → C3)^[3*m] f₀ = cycleGain q r c ^ m • f₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, three_steps hc, scale_iterate, ih,
      smul_smul, pow_succ']

def residue (q c : ℂ) (f₀ f₁ f₂ : C3) (j : Fin 3) : C3 :=
  if j = 0 then f₀ else if j = 1 then q • f₁ else (q^2*c) • f₂

theorem remaining_steps (hc : FourierCycle A q r c f₀ f₁ f₂) (j : Fin 3) :
    (A : C3 → C3)^[j.val] f₀ = residue q c f₀ f₁ f₂ j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rfl
  · exact hc.first
  · change A (A f₀) = (q^2*c) • f₂
    rw [hc.first, map_smul, hc.second, smul_smul]
    congr 1
    ring

theorem handoff (h : Eigenbra B χ μ) (hc : FourierCycle A q r c f₀ f₁ f₂)
    (gain : ℂ) (x : H) (m : ℕ) (j : Fin 3) :
    extract χ ((transfer A B)^[3*m+j.val] (prepare gain x f₀)) =
      (gain * overlap χ x * μ^(3*m+j.val) * cycleGain q r c ^ m) • residue q c f₀ f₁ f₂ j := by
  rw [prepared_extraction A h, Nat.add_comm (3*m), Function.iterate_add_apply, cycles hc,
    scale_iterate, remaining_steps hc, smul_smul]

theorem orthogonal_preparation (A : C3 →ₗ[ℂ] C3) (h : Eigenbra B χ μ)
    (gain : ℂ) (x : H) (f : C3) (n : ℕ) (hz : overlap χ x = 0) :
    extract χ ((transfer A B)^[n] (prepare gain x f)) = 0 := by
  rw [prepared_extraction A h, hz, mul_zero, zero_mul, zero_smul]

/-- A shear has the first coordinate vector as a right eigenvector. -/
def shear : H →ₗ[ℂ] H where
  toFun x i := if i = 0 then x 0 + x 1 else x 1
  map_add' x y := by funext i; by_cases hi : i = 0 <;> simp [hi]; ring
  map_smul' s x := by funext i; by_cases hi : i = 0 <;> simp [hi]; ring

def firstAxis : H := fun i => if i = 0 then 1 else 0

theorem right_eigenvector_insufficient :
    shear firstAxis = (1:ℂ) • firstAxis ∧ ¬ Eigenbra shear firstAxis 1 := by
  constructor
  · funext i
    by_cases hi : i = 0 <;> simp [shear, firstAxis, hi]
  · intro h
    have := h (fun _ => 1)
    norm_num [overlap, shear, firstAxis] at this

end TriOctagon.Product
