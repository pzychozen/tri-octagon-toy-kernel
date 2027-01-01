import TriOctagon.ABCIdentityStage

/-!
# Two parameter combinations in the fixed-host real Jacobian

P is the zero-sum projection, distinct from the gauge slice in Paper G.
The four evaluations for the mixed term freeze the diagonal entries.
Only the selected coefficients are identified with the native radialMap.
-/

set_option autoImplicit false
noncomputable section
namespace TriOctagon.FourHost

open FlipArithmetic (U Site val)
open FlipJet (sumR radialMap)

def P (x : U) : U := fun i => x i - sumR x / 3

def L (x : U) : U := fun i => sumR x - 3 * x i

def D (d x : U) : U := fun i => d i * x i

def dataD (u : U) : U := fun i => val u (FlipJet.k i) - 3 * (u i)^2

def J (d : U) (e g : ℝ) (x : U) : U :=
  fun i => x i + e * D d x i + g * L x i

def two (d : U) (e g : ℝ) (x : U) : U := P (J d e g (J d e g (P x)))

def mixed (d : U) (e g : ℝ) (x : U) : U :=
  fun i => two d e g x i - two d e 0 x i - two d 0 g x i + two d 0 0 x i

theorem projected_sum (x : U) : sumR (P x) = 0 := by
  unfold P sumR
  ring

theorem project_twice (x : U) : P (P x) = P x := by
  funext i
  change P x i - sumR (P x) / 3 = _
  rw [projected_sum]
  ring

theorem graph_projected (x : U) (i : Site) : L (P x) i = -3 * P x i := by
  rw [L,projected_sum]
  ring

theorem one (d : U) (e g : ℝ) (x : U) (i : Site) :
    P (J d e g x) i = (1-3*g)*P x i + e*P (D d x) i := by
  simp only [P,J,L,sumR]
  ring

theorem one_contrast (d : U) (e g : ℝ) (x : U) (i : Site) :
    P (J d e g (P x)) i - P x i = e*P (D d (P x)) i - 3*g*P x i := by
  rw [one,project_twice]
  ring

theorem weighted (d : U) (e g : ℝ) (x : U) (i : Site) :
    P (D d (J d e g (P x))) i =
      (1-3*g)*P (D d (P x)) i + e*P (D d (D d (P x))) i := by
  have w (j : Site) : J d e g (P x) j = (1-3*g)*P x j + e*D d (P x) j := by
    rw [J,graph_projected]
    ring
  let y := P x
  have h (j : Site) : J d e g y j = (1-3*g)*y j + e*D d y j := w j
  change P (D d (J d e g y)) i = (1-3*g)*P (D d y) i + e*P (D d (D d y)) i
  simp only [P,D,sumR,h]
  ring

theorem expansion (d : U) (e g : ℝ) (x : U) (i : Site) :
    two d e g x i =
      (1-3*g)^2 * P x i + 2*e*(1-3*g)*P (D d (P x)) i +
        e^2*P (D d (D d (P x))) i := by
  rw [two,one,one,project_twice,weighted]
  ring

theorem mixed_term (d : U) (e g : ℝ) (x : U) (i : Site) :
    mixed d e g x i = -(6*e*g)*P (D d (P x)) i := by
  simp only [mixed,expansion]
  ring

theorem radial (u : U) : radialMap u = J (dataD u) (1/20) (1/5) := by
  funext x i
  simp only [radialMap,FlipJet.d,FlipJet.sq,FlipJet.u,J,L,D,dataD,
    FlipArithmetic.val_sub,FlipArithmetic.val_add,FlipArithmetic.val_mul,
    FlipArithmetic.val_coord,FlipJet.g_val,M2Series.coefficient_eps,M2Series.coefficient_three]
  ring

theorem native_one (u x : U) (i : Site) :
    P (radialMap u (P x)) i - P x i =
      (1/20)*P (D (dataD u) (P x)) i - (3/5)*P x i := by
  rw [radial,one_contrast]
  ring

theorem native_two (u x : U) (i : Site) :
    P (radialMap u (radialMap u (P x))) i =
      (4/25)*P x i + (1/25)*P (D (dataD u) (P x)) i +
      (1/400)*P (D (dataD u) (D (dataD u) (P x))) i := by
  rw [radial,← two,expansion]
  ring

theorem native_mixed (u x : U) (i : Site) :
    mixed (dataD u) (1/20) (1/5) x i = -(3/50)*P (D (dataD u) (P x)) i := by
  rw [mixed_term]
  ring

def ratio (e c : ℝ) := e / c
def magnitude (e c : ℝ) := 2*e*c

theorem cancellation (e c : ℝ) (hc : c ≠ 0) :
    ratio e c * magnitude e c = 2*e^2 := by
  unfold ratio magnitude
  field_simp

theorem dictionary :
    ratio (1/20) (3*(1/5)) = 1/12 ∧
    magnitude (1/20) (3*(1/5)) = 3/50 ∧
    ratio (1/20) (3*(1/5)) * magnitude (1/20) (3*(1/5)) = 1/200 := by
  norm_num [ratio,magnitude]

/-- Rescaling the diagonal convention leaves the matrix unchanged but
changes the numerical dictionary. -/
theorem reparametrize (d : U) (e g r : ℝ) (hr : r ≠ 0) :
    J (fun j => r*d j) (e/r) g = J d e g := by
  funext x i
  simp only [J,D]
  field_simp

theorem scale_control (u : U) :
    J (fun j => 2*dataD u j) (1/40) (1/5) = radialMap u ∧
    ratio (1/40) (3*(1/5)) = 1/24 ∧
    magnitude (1/40) (3*(1/5)) = 3/100 ∧
    ratio (1/40) (3*(1/5)) * magnitude (1/40) (3*(1/5)) = 1/800 := by
  constructor
  · rw [radial,show (1/40 : ℝ) = (1/20)/2 by norm_num]
    exact reparametrize _ _ _ _ (by norm_num)
  · norm_num [ratio,magnitude]

end TriOctagon.FourHost
