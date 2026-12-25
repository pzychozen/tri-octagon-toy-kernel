module

public import TriOctagon.CrossEnergy
public import TriOctagon.BoundCurrent

/-!
# GM01 E4–E5, exterior potentials from the actual current

The integration variable is relative to the body center. Compact support
lets us transfer a derivative from the source onto the Newton kernel.
Only the exterior observation point is restricted.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CurrentPotential

open Stores Decay PosedSource MomentLaw MeasureTheory Filter Topology
open RadialSource RadialMean NewtonKernel FieldWork

variable (P : Profile) {x : V}

theorem gap (hx : P.radius < magnitude x) {u : V} (hu : magnitude u ≤ P.radius) :
    0 < magnitude (x-u) := by
  rw [sub_eq_add_neg]
  apply local_pos P hx
  simpa [magnitude,dot] using hu

theorem weighted_int (hx : P.radius < magnitude x) (i : Fin 3) :
    Integrable (fun u => d i P.value u * K (x-u)) := by
  have hd : Continuous (d i P.value) :=
    (P.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  refine compact_integrable P.positive (fun u hu => hd.continuousAt.mul
    ((k_cont (gap P hx hu)).comp (f := fun y => x-y) (by fun_prop))) ?_
  exact fun u hu => by simp [d,d_outside P u hu]

theorem weighted (hx : P.radius < magnitude x) (i : Fin 3) :
    (∫ u, d i P.value u * K (x-u)) = NewtonKernel.grad x (axis i) := by
  let F : Scalar := fun u => P.value u * K (x-u)
  let T : Scalar := fun u => d i P.value u * K (x-u)
  let H : Scalar := fun u => P.value u * NewtonKernel.grad (x-u) (axis i)
  have hd : Continuous (d i P.value) :=
    (P.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc (u : V) (hu : magnitude u ≤ P.radius) :
      ContinuousAt (fun y => NewtonKernel.grad (x-y) (axis i)) u :=
    (RadialPair.grad_cont _ _ (gap P hx hu)).comp (f := fun y => x-y) (by fun_prop)
  have he : (∫ u, T u - H u) = 0 := by
    refine coordinate_rate (f := F) P.positive i
      (fun u hu => by simp [F,outside P u hu])
      (fun u hu => by simp [T,H,d,d_outside P u hu,outside P u hu]) ?_ ?_
    · intro u hu
      exact (hd.continuousAt.mul ((k_cont (gap P hx hu)).comp (f := fun y => x-y)
        (by fun_prop))).sub (P.smooth.continuous.continuousAt.mul (hc u hu))
    intro v t ht
    have hv : HasDerivAt (fun s : ℝ => v+s • axis i) (axis i) t := by
      simpa using ((hasDerivAt_id' t).smul_const (axis i)).const_add v
    have hp := (RadialSource.regular P _).comp_hasDerivAt _ hv
    have hk := newton_rate (hv.const_sub x) (gap P hx ht)
    convert hp.mul hk using 1
    · rfl
    simp only [T,H,d,K,NewtonKernel.grad,dot,Pi.neg_apply,Function.comp_apply]
    ring
  have hi : Integrable H := product P hc
  rw [integral_sub (weighted_int P hx i) hi,sub_eq_zero] at he
  exact he.trans ((CrossEnergy.reflected P (fun u => NewtonKernel.grad u (axis i)) x).trans
    (RadialPair.gradient P _ hx))

def phi (G m : ℝ) (z : V) : ℝ := -G * ∫ u, (m*P.value u)*K (z-u)

theorem scalar (G m : ℝ) (hx : P.radius < magnitude x) :
    phi P G m x = -G*m*K x := by
  simp_rw [phi,mul_assoc]
  rw [integral_const_mul,CrossEnergy.reflected,exterior P hx]

def magnet (m : V) : Vector := fun u => P.value u • m

def potential (C : ℝ) (m : V) (z : V) : V :=
  fun i => C * ∫ u, curl (magnet P m) u i * K (z-u)

def exteriorA (C : ℝ) (m z : V) : V :=
  C • Forces.cross (fun i => NewtonKernel.grad z (axis i)) m

theorem cyclic (M : Vector) (u : V) (i : Fin 3) :
    curl M u i = d (i+1) (comp M (i+2)) u - d (i+2) (comp M (i+1)) u := by
  fin_cases i <;> rfl

theorem cross_cyclic (a b : V) (i : Fin 3) :
    Forces.cross a b i = a (i+1)*b (i+2) - a (i+2)*b (i+1) := by
  fin_cases i <;> rfl

theorem current (m u : V) (i : Fin 3) :
    curl (magnet P m) u i = d (i+1) P.value u * m (i+2) - d (i+2) P.value u * m (i+1) := by
  rw [cyclic]
  have he (i : Fin 3) : comp (magnet P m) i = fun u => P.value u * m i := rfl
  simp only [he,d,smul_eq_mul,
    fderiv_mul_const ((RadialSource.regular P u).differentiableAt),smul_apply]
  ring

theorem vector (C : ℝ) (m : V) (hx : P.radius < magnitude x) :
    potential P C m x = exteriorA C m x := by
  funext i
  have he (u : V) : curl (magnet P m) u i * K (x-u) =
      d (i+1) P.value u * K (x-u) * m (i+2) -
      d (i+2) P.value u * K (x-u) * m (i+1) := by rw [current]; ring
  simp only [potential,exteriorA,Pi.smul_apply,smul_eq_mul,cross_cyclic,he]
  rw [integral_sub ((weighted_int P hx _).mul_const _) ((weighted_int P hx _).mul_const _),
    integral_mul_const,integral_mul_const,weighted P hx,weighted P hx]

end TriOctagon.CurrentPotential
