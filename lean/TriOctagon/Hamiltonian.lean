module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Phase bridge II–III. The positive coordinate chart and the chosen
symplectic sign apply to the comparison clock on fixed oriented planes. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Hamiltonian
open scoped Real Topology

abbrev Plane := ℝ × ℝ
def omega (v w : Plane) := v.1*w.2-v.2*w.1
def H (ν : ℝ) (x : Plane) := ν*(x.1^2+x.2^2)/2
def dH (ν : ℝ) (x w : Plane) := ν*(x.1*w.1+x.2*w.2)
def angular (ν : ℝ) (x : Plane) : Plane := (ν*x.2,-ν*x.1)
def encode (x : Plane) : ℂ := ↑x.1 + ↑x.2 * Complex.I

theorem derivative (ν : ℝ) (x w : Plane) :
    HasDerivAt (fun t : ℝ => H ν (x+t • w)) (dH ν x w) 0 := by
  have hd (a b : ℝ) := (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a).pow 2
  convert (((hd x.1 w.1).add (hd x.2 w.2)).const_mul ν).div_const 2 using 1
  · rfl
  norm_num [dH]
  ring

theorem contraction (ν : ℝ) (x v : Plane) :
    (∀ w, omega v w = dH ν x w) ↔ v = angular ν x := by
  constructor
  · intro h
    have a := h (0,1)
    have b := h (1,0)
    simp [omega,dH] at a b
    exact Prod.ext a (by simp [angular]; linarith)
  · rintro rfl w
    simp only [angular,omega,dH]
    ring

theorem complex_rate (ν : ℝ) (x : Plane) :
    encode (angular ν x) = -Complex.I*ν*encode x := by
  simp [encode,angular]
  apply Complex.ext <;> simp

def orbit (ν : ℝ) (z : ℂ) (t : ℝ) := Complex.exp (-Complex.I*ν*t)*z

theorem solution (ν : ℝ) (z : ℂ) (t : ℝ) :
    orbit ν z 0 = z ∧ HasDerivAt (orbit ν z) (-Complex.I*ν*orbit ν z t) t := by
  refine ⟨by simp [orbit],?_⟩
  convert (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I*(ν:ℂ))).cexp.mul_const z) using 1
  · rfl
  simp [orbit]
  ring

def chart (a θ : ℝ) : Plane := (√(2*a)*Real.cos θ,√(2*a)*Real.sin θ)
def dChart (a θ : ℝ) (v : Plane) : Plane :=
  (v.1/√(2*a)*Real.cos θ-√(2*a)*Real.sin θ*v.2,
   v.1/√(2*a)*Real.sin θ+√(2*a)*Real.cos θ*v.2)

theorem polar {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    encode (chart a θ) = ↑(√(2*a))*Complex.exp (↑θ*Complex.I) ∧
    ‖encode (chart a θ)‖^2/2 = a := by
  have he : encode (chart a θ) = ↑(√(2*a))*Complex.exp (↑θ*Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [chart,encode]
    ring
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,Real.sq_sqrt (by positivity)]
  exact ⟨rfl,by ring⟩

theorem chart_derivative {a : ℝ} (ha : 0 < a) (θ : ℝ) (v : Plane) :
    HasDerivAt (fun t : ℝ => chart (a+t*v.1) (θ+t*v.2)) (dChart a θ v) 0 := by
  have A := (((hasDerivAt_id' (0:ℝ)).mul_const v.1).const_add a).const_mul 2
  have R := A.sqrt (by simp; positivity)
  have P := ((hasDerivAt_id' (0:ℝ)).mul_const v.2).const_add θ
  convert HasDerivAt.prodMk (R.mul P.cos) (R.mul P.sin) using 1
  · rfl
  simp only [dChart,Prod.ext_iff,zero_mul,add_zero,one_mul]
  constructor <;> field_simp
  ring

theorem area {a : ℝ} (ha : 0 < a) (θ : ℝ) (v w : Plane) :
    omega (dChart a θ v) (dChart a θ w) = omega v w := by
  have hr : 0 < √(2*a) := by positivity
  unfold omega dChart
  dsimp only
  field_simp
  linear_combination (v.1*w.2-v.2*w.1)*(√(2*a))^2*(Real.sin_sq_add_cos_sq θ)

abbrev Actions (n : ℕ) := Fin n → ℝ
variable {n : ℕ}
def unit (i : Fin n) : Actions n := Pi.single i 1

/-- The clock one-form A has coefficients -ϖᵢ. These are the signed
angular velocities in the fixed dI ∧ dφ convention. -/
def rate (A : Actions n → Actions n →L[ℝ] ℝ) (x : Actions n) (i : Fin n) :=
  -A x (unit i)

theorem partial_rate {A : Actions n → Actions n →L[ℝ] ℝ} {x : Actions n}
    (hd : DifferentiableAt ℝ A x) (i : Fin n) :
    fderiv ℝ (fun y => rate A y i) x = -((fderiv ℝ A x).flip (unit i)) := by
  have hh := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (unit i) x (𝕜 := ℝ))).neg
  change fderiv ℝ (-(fun y => A y (unit i))) x = _
  simpa using hh.fderiv

theorem symmetric {B : Actions n →L[ℝ] Actions n →L[ℝ] ℝ}
    (h : ∀ i j, B (unit j) (unit i) = B (unit i) (unit j)) (u v : Actions n) :
    B u v = B v u := by
  have e (x : Actions n) : x = ∑ i, x i • unit i := pi_eq_sum_univ' x
  rw [e u,e v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h]; ring

/-- On every open convex chart a primitive exists iff the rate Jacobian
is symmetric. One can use arbitrarily small balls in an open action domain. -/
theorem integrability {s : Set (Actions n)} (hs : Convex ℝ s) (ho : IsOpen s)
    {A : Actions n → Actions n →L[ℝ] ℝ} (hd : DifferentiableOn ℝ A s) :
    (∃ F : Actions n → ℝ, ∀ x ∈ s, HasFDerivAt F (A x) x) ↔
    ∀ x ∈ s, ∀ i j, fderiv ℝ (fun y => rate A y i) x (unit j) =
                      fderiv ℝ (fun y => rate A y j) x (unit i) := by
  constructor
  · rintro ⟨F,hF⟩ x hx i j
    have d := hd.differentiableAt (ho.mem_nhds hx)
    have e : ∀ᶠ y in 𝓝 x, HasFDerivAt F (A y) y := Filter.eventually_of_mem (ho.mem_nhds hx) hF
    simpa [partial_rate d] using congrArg Neg.neg
      (second_derivative_symmetric_of_eventually e d.hasFDerivAt (unit j) (unit i))
  · intro h
    apply hs.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hd
    intro x hx
    apply symmetric
    simpa [partial_rate (hd.differentiableAt (ho.mem_nhds hx))] using h x hx

end TriOctagon.Hamiltonian
