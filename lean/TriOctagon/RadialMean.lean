module

public import TriOctagon.RadialKernel

/-!
# The exact exterior Newton potential of a radial density

The integral is over ordinary three-dimensional volume. No mean-value
axiom, choice of spherical chart or exterior estimate enters the proof.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.RadialMean

open Stores MomentLaw PosedSource RadialSource RadialKernel Decay MeasureTheory Filter Topology Real

def K (x : V) := 1/magnitude x
def mean (P : Profile) (f : Scalar) (x : V) := ∫ u, P.value u * f (x+u)

variable (P : Profile) {x : V}

theorem local_pos (hx : P.radius < magnitude x) {u : V} (hu : magnitude u ≤ P.radius) :
    0 < magnitude (x+u) :=
  (sub_pos.mpr (hu.trans_lt hx)).trans_le (within_ball x u)

theorem flow_rate (hx : P.radius < magnitude x) (i : Fin 3)
    (u : ℝ → V) (t : ℝ) (hu : HasDerivAt u (axis i) t) (hr : magnitude (u t) ≤ P.radius) :
    HasDerivAt (fun s => flow P x i (u s)) (partialFlux P x i (u t)) t := by
  have hd : HasDerivAt (fun s => P.value (u s)) (d i P.value (u t)) t :=
    (RadialSource.regular P _).comp_hasDerivAt t hu
  exact (hd.mul (num_rate x hu)).fun_div (den_rate x hu (local_pos P hx hr))
    (den_pos (hr.trans_lt hx)).ne'

theorem vanish (i : Fin 3) (x u : V) (hu : P.radius < magnitude u) :
    partialFlux P x i u = 0 := by
  simp [partialFlux,d,d_outside P u hu,outside P u hu]

theorem partial_reg (hx : P.radius < magnitude x) (i : Fin 3) {u : V}
    (hu : magnitude u ≤ P.radius) : ContinuousAt (partialFlux P x i) u := by
  have hd : Continuous (d i P.value) :=
    (P.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hp := P.smooth.continuous
  have hm := radius_continuous
  have hq : ContinuousAt (fun y => dQ x y i) u := by
    unfold dQ
    refine continuousAt_const.mul (continuousAt_const.add
      (continuousAt_const.mul (ContinuousAt.div ?_ ?_ (local_pos P hx hu).ne')))
    · exact continuousAt_const.add (continuous_apply i).continuousAt
    · exact radius_continuous.continuousAt.comp (f := fun y => x+y) (by fun_prop)
  unfold partialFlux
  refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (den_pos (hu.trans_lt hx)).ne')
  all_goals simp only [N,dN,Q,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; fun_prop

theorem partial_integrable (hx : P.radius < magnitude x) (i : Fin 3) :
    Integrable (partialFlux P x i) :=
  compact_integrable P.positive (fun _ hu => partial_reg P hx i hu) (vanish P i x)

theorem partial_zero (hx : P.radius < magnitude x) (i : Fin 3) :
    (∫ u, partialFlux P x i u) = 0 := by
  refine coordinate_rate (f := flow P x i) P.positive i
    (fun u hu => by simp [flow,outside P u hu]) (vanish P i x)
    (fun _ hu => partial_reg P hx i hu) ?_
  intro v t ht
  exact flow_rate P hx i _ t (by simpa using
    ((hasDerivAt_id' t).smul_const (axis i)).const_add v) ht

theorem k_cont {v : V} (h : 0 < magnitude v) : ContinuousAt K v :=
  continuousAt_const.div radius_continuous.continuousAt h.ne'

theorem exterior (hx : P.radius < magnitude x) : mean P K x = K x := by
  have hi := product P (g := fun u => K (x+u)) (fun u hu =>
    (k_cont (local_pos P hx hu)).comp (f := fun y => x+y) (by fun_prop))
  have he (u : V) : (∑ i, partialFlux P x i u) =
      P.value u * K (x+u) - P.value u * K x := by
    rcases le_or_gt (magnitude u) P.radius with h|h
    · rw [divergence P (h.trans_lt hx),mul_sub]
      rfl
    · simp [vanish P _ x u h,outside P u h]
  have hz : (∫ u, ∑ i, partialFlux P x i u) = 0 := by
    rw [integral_finsetSum _ (fun i _ => partial_integrable P hx i)]
    exact Finset.sum_eq_zero (fun i _ => partial_zero P hx i)
  simp_rw [he] at hz
  rw [integral_sub hi ((profile_integrable P).mul_const (K x)),integral_mul_const,P.unit,
    one_mul] at hz
  exact sub_eq_zero.mp hz

end TriOctagon.RadialMean
