module

public import TriOctagon.StaticLoad
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Tactic.FinCases

/-! GM01 E1a–E1b. Radial smoothing in three physical coordinates. The topology
and product Lebesgue measure are those on V. The radius uses the Euclidean dot
product, not the coordinate sup norm. No field equation is part of the source. -/

@[expose] public section
noncomputable section
namespace TriOctagon.PosedSource
open Stores Readouts MomentLaw MeasureTheory
open scoped ContDiff

structure Profile where
  radius : ℝ
  positive : 0 < radius
  value : V → ℝ
  smooth : ContDiff ℝ ∞ value
  nonneg : ∀ x, 0 ≤ value x
  radial : ∀ x y, dot x x = dot y y → value x = value y
  outside : ∀ x, radius^2 < dot x x → value x = 0
  unit : (∫ x, value x) = 1

private theorem compact {f : V → ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ x, a^2 < dot x x → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 a)
  intro x hx
  have he : dot x x ≤ a^2 := le_of_not_gt (fun hu => hx (h x hu))
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg ha.le]
  intro i
  rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) ha.le,sq_abs]
  unfold dot at he
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]

def bump (a : ℝ) (x : V) := expNegInvGlue (a^2-dot x x)

theorem bump_smooth (a : ℝ) : ContDiff ℝ ∞ (bump a) := by
  have h : ContDiff ℝ ∞ (fun x : V => a^2-dot x x) := by unfold dot; fun_prop
  exact expNegInvGlue.contDiff.comp h

theorem bump_outside (a : ℝ) (x : V) (h : a^2 < dot x x) : bump a x = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h.le)

theorem bump_integral {a : ℝ} (ha : 0 < a) : 0 < ∫ x, bump a x := by
  have hc := (bump_smooth a).continuous
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 0) hc
    (hc.integrable_of_hasCompactSupport (compact ha (bump_outside a)))
    (fun x => expNegInvGlue.nonneg _)
  exact (expNegInvGlue.pos_of_pos (by simpa [dot] using sq_pos_of_pos ha :
    0 < a^2-dot (0:V) 0)).ne'

/-- An explicit smooth, nonnegative profile for every positive radius. -/
def normalized (a : ℝ) (ha : 0 < a) : Profile where
  radius := a
  positive := ha
  value x := bump a x / ∫ y, bump a y
  smooth := (bump_smooth a).div_const _
  nonneg x := div_nonneg (expNegInvGlue.nonneg _) (bump_integral ha).le
  radial x y h := by simp only [bump,h]
  outside x h := by rw [bump_outside a x h,zero_div]
  unit := by rw [integral_div,div_self (bump_integral ha).ne']

variable (P : Profile)

def atCenter (c x : V) := P.value (x-c)

theorem profile_integrable : Integrable P.value :=
  P.smooth.continuous.integrable_of_hasCompactSupport (compact P.positive P.outside)

theorem translated (c : V) :
    ContDiff ℝ ∞ (atCenter P c) ∧ HasCompactSupport (atCenter P c) ∧
    (∫ x, atCenter P c x) = 1 := by
  refine ⟨P.smooth.comp (contDiff_id.sub contDiff_const),?_,?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c P.radius)
    intro x hx
    have hs : dot (x-c) (x-c) ≤ P.radius^2 := le_of_not_gt (fun hu => hx (P.outside _ hu))
    rw [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg P.positive.le]
    intro i
    rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) P.positive.le,sq_abs]
    generalize x-c = y at *
    unfold dot at hs
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0),sq_nonneg (y 1),sq_nonneg (y 2)]
  · exact (integral_sub_right_eq_self P.value c).trans P.unit

theorem signed_center : (∫ x, P.value x • x) = (0:V) := by
  have h (x : V) : P.value (-x) = P.value x :=
    P.radial _ _ (by simp [dot])
  have hi := integral_neg_eq_self (fun x => P.value x • x) (volume : Measure V)
  simp only [h,smul_neg,integral_neg] at hi
  exact neg_eq_self.mp hi

theorem barycenter (c : V) : (∫ x, atCenter P c x • x) = c := by
  have ha : Integrable (fun x => P.value x • x) :=
    (P.smooth.continuous.smul continuous_id).integrable_of_hasCompactSupport
      (compact P.positive P.outside).smul_right
  rw [← integral_add_right_eq_self (fun x => atCenter P c x • x) c]
  simp only [atCenter,add_sub_cancel_right,smul_add]
  rw [integral_add ha ((profile_integrable P).smul_const c),signed_center,integral_smul_const,
    P.unit,one_smul,zero_add]

structure Body where
  center : V
  rotation : Pose
  rigid : Orthogonal rotation
  proper : LinearMap.det rotation = 1
  cloud : Profile
  base : ℝ
  base_nn : 0 ≤ base
  state : Triad

variable (B : Body) (α κ : ℝ)

def assigned : Source := (mass B.base α B.state,moment B.rotation κ B.state)
def density (x : V) : Source := atCenter B.cloud B.center x • assigned B α κ

theorem radial_pose (x : V) :
    atCenter B.cloud B.center (B.center+B.rotation x) = B.cloud.value x := by
  rw [atCenter,add_sub_cancel_left]
  exact B.cloud.radial _ _ (B.rigid x x)

theorem density_nonnegative (hα : 0 < α) (x : V) : 0 ≤ (density B α κ x).1 := by
  have hs : 0 ≤ intensity B.state := by
    unfold intensity
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  exact mul_nonneg (B.cloud.nonneg _) (add_nonneg B.base_nn (mul_nonneg hα.le hs))

theorem support (x : V) (h : B.cloud.radius^2 < dot (x-B.center) (x-B.center)) :
    density B α κ x = 0 := by
  rw [density,atCenter,B.cloud.outside _ h,zero_smul]

theorem regular : ContDiff ℝ ∞ (density B α κ) ∧ HasCompactSupport (density B α κ) := by
  obtain ⟨hs,hc,_⟩ := translated B.cloud B.center
  exact ⟨hs.smul contDiff_const,hc.smul_right⟩

theorem integrable : Integrable (density B α κ) :=
  (regular B α κ).1.continuous.integrable_of_hasCompactSupport (regular B α κ).2

theorem stored : (∫ x, density B α κ x) = assigned B α κ := by
  unfold density
  rw [integral_smul_const,(translated _ _).2.2,one_smul]

theorem components :
    (∫ x, (density B α κ x).1) = B.base + α*intensity B.state ∧
    (∫ x, (density B α κ x).2) = κ • B.rotation (Magnetic.axial B.state) := by
  simp only [density,assigned,Prod.smul_fst,Prod.smul_snd,integral_smul_const,
    (translated _ _).2.2,one_smul]
  exact ⟨rfl,rfl⟩

theorem mass_positive (hα : 0 < α) (hp : 0 < B.base ∨ 0 < intensity B.state) :
    0 < ∫ x, (density B α κ x).1 := by
  rw [(components B α κ).1]
  rcases hp with h|h
  · have hi : 0 ≤ intensity B.state := by
      unfold intensity
      exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
        (Complex.normSq_nonneg _)
    exact add_pos_of_pos_of_nonneg h (mul_nonneg hα.le hi)
  · exact add_pos_of_nonneg_of_pos B.base_nn (mul_pos hα h)

theorem mirror_density (x : V) :
    let other := {B with state := mirror B.state}
    (density other α κ x).1 = (density B α κ x).1 ∧
    (density other α κ x).2 = -(density B α κ x).2 := by
  obtain ⟨hm,hp⟩ := preparation B.rotation κ B.base α B.state
  simp only [density,assigned,Prod.smul_fst,Prod.smul_snd,hm,hp,smul_neg,and_self]

theorem ensemble {ι : Type*} (A : Finset ι) (body : ι → Body) :
    (∫ x, ∑ i ∈ A, density (body i) α κ x) = ∑ i ∈ A, assigned (body i) α κ := by
  rw [integral_finsetSum A (fun i _ => integrable (body i) α κ)]
  exact Finset.sum_congr rfl fun i _ => stored (body i) α κ

theorem ensemble_smooth {ι : Type*} (A : Finset ι) (body : ι → Body) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ A, density (body i) α κ x) :=
  ContDiff.sum fun i _ => (regular (body i) α κ).1

/-- Recover the exact two sources used by the fixed-center pair potential. -/
theorem fixed_pair (D : StaticLoad.Data) (q : StaticLoad.Bodies) (A B : Body)
    (ha : A.base = D.m₁) (hb : B.base = D.m₂) (hu : A.state = q.1) (hv : B.state = q.2)
    (hr : A.rotation = D.R₁) (hs : B.rotation = D.R₂) :
    energy D.G D.C D.r D.n (∫ x, density A D.α D.κ x) (∫ x, density B D.α D.κ x) =
      StaticLoad.pair D q := by
  rw [stored,stored,assigned,assigned,ha,hb,hu,hv,hr,hs]
  rfl

end TriOctagon.PosedSource
