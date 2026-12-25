module

public import TriOctagon.RadialPair

/-!
# GM02 (13)–(14), disjoint smooth radial sources

Average in both variables with opposite signs. The body-level theorem
integrates the actual densities in space and uses only the strict distance
between the supports. The translation derivative holds on that open set.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CrossEnergy

open Stores PosedSource MomentLaw MeasureTheory Set Topology Filter
open RadialSource RadialMean RadialPair NewtonKernel

variable (P Q : Profile) {x : V}

def double (f : V → ℝ) (x : V) : ℝ :=
  ∫ u, P.value u * ∫ v, Q.value v * f (x+u-v)

theorem reflected (f : V → ℝ) (z : V) :
    (∫ v, P.value v * f (z-v)) = RadialMean.mean P f z := by
  rw [← integral_neg_eq_self (fun v => P.value v * f (z-v)) (volume : Measure V)]
  have he : ∀ v, P.value (-v) = P.value v := fun v => P.radial _ _ (by simp [dot])
  simp only [he,sub_neg_eq_add,RadialMean.mean]

theorem double_eq {f : V → ℝ}
    (hP : ∀ z, P.radius < magnitude z → RadialMean.mean P f z = f z)
    (hQ : ∀ z, Q.radius < magnitude z → RadialMean.mean Q f z = f z)
    (hx : P.radius + Q.radius < magnitude x) :
    double P Q f x = f x := by
  refine Eq.trans ?_ (hP x (by linarith [Q.positive]))
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : P.radius < magnitude u
  · simp only [outside P u hu, zero_mul]
  rw [reflected, hQ _ (by linarith [within_ball x u])]

theorem double_newton (hx : P.radius + Q.radius < magnitude x) :
    double P Q K x = 1 / magnitude x :=
  double_eq P Q (fun _ => exterior P) (fun _ => exterior Q) hx

theorem double_hessian (a b : V) (hx : P.radius + Q.radius < magnitude x) :
    double P Q (fun z => hess z a b) x = hess x a b :=
  double_eq P Q (fun _ => hessian P a b) (fun _ => hessian Q a b) hx

variable (G C : ℝ) (a b : Source)

theorem pointwise (z : V) :
    Forces.potential G C a b z = (-G*a.1*b.1)*K z - C*hess z a.2 b.2 := by
  simp only [Forces.potential,Forces.magnetic,K,hess,invR,dot]
  ring

theorem exterior_energy (hx : P.radius < magnitude x) :
    RadialMean.mean P (Forces.potential G C a b) x = Forces.potential G C a b x := by
  have he (u : V) : P.value u * Forces.potential G C a b (x+u) =
      (-G*a.1*b.1)*(P.value u*K (x+u)) - C*(P.value u*hess (x+u) a.2 b.2) := by
    rw [pointwise]
    ring
  unfold RadialMean.mean
  simp_rw [he]
  rw [integral_sub ((cloud_integrable P (fun _ => k_cont) hx).const_mul _)
    ((cloud_integrable P (hess_cont a.2 b.2) hx).const_mul _),
    integral_const_mul,integral_const_mul]
  exact ((congrArg₂ (fun r s => (-G*a.1*b.1)*r - C*s) (exterior P hx)
    (hessian P a.2 b.2 hx))).trans (pointwise G C a b x).symm

theorem finite (hx : P.radius + Q.radius < magnitude x) :
    double P Q (Forces.potential G C a b) x =
      energy G C (magnitude x) (Forces.unit x) a b :=
  (double_eq P Q (fun _ => exterior_energy P G C a b)
    (fun _ => exterior_energy Q G C a b) hx).trans (Forces.pair_energy G C a b x)

theorem finite_rate {q : ℝ → V} {v : V} {t : ℝ} (hq : HasDerivAt q v t)
    (hx : P.radius + Q.radius < magnitude (q t)) :
    HasDerivAt (fun s => double P Q (Forces.potential G C a b) (q s))
      (-dot (Forces.net G C a b (q t)) v) t := by
  apply (Forces.pair_rate G C a b hq (by linarith [P.positive,Q.positive])).congr_of_eventuallyEq
  have hc : ContinuousAt (fun s => magnitude (q s)) t :=
    radius_continuous.continuousAt.comp hq.continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hx)] with s hs
  exact double_eq P Q (fun _ => exterior_energy P G C a b)
    (fun _ => exterior_energy Q G C a b) hs

theorem scale (r s : ℝ) (z : V) :
    Forces.potential G C (r • a) (s • b) z = r*(s*Forces.potential G C a b z) := by
  simp only [Forces.potential,Forces.magnetic,dot,Prod.smul_fst,Prod.smul_snd,
    Pi.smul_apply,smul_eq_mul]
  ring

theorem density_pair (A B : Body) (α κ : ℝ)
    (hx : A.cloud.radius + B.cloud.radius < magnitude (A.center-B.center)) :
    (∫ u, ∫ v, Forces.potential G C (density A α κ u) (density B α κ v) (u-v)) =
      energy G C (magnitude (A.center-B.center)) (Forces.unit (A.center-B.center))
        (assigned A α κ) (assigned B α κ) := by
  refine Eq.trans ?_ (finite A.cloud B.cloud G C _ _ hx)
  rw [← integral_add_right_eq_self _ A.center]
  apply integral_congr_ae
  filter_upwards with u
  rw [← integral_add_right_eq_self _ B.center, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [density,atCenter,add_sub_cancel_right,scale]
  rw [show u+A.center-(v+B.center) = A.center-B.center+u-v by abel]

end TriOctagon.CrossEnergy
