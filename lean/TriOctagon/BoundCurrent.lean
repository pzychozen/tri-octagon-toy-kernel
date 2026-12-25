module

public import TriOctagon.FieldWork
public import TriOctagon.PosedSource
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# GM01 E5–E6, the bound current

The continuity identity is local. The magnetic moment integral uses
integration by parts with compact support, including for a whole ensemble.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.BoundCurrent

open Stores Decay FieldWork MeasureTheory PosedSource
open scoped ContDiff

def div (M : Vector) (x : V) : ℝ :=
  d 0 (comp M 0) x + d 1 (comp M 1) x + d 2 (comp M 2) x

theorem mixed {f : Scalar} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : V) :
    d i (d j f) x = d j (d i f) x := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
  have hr (a b : Fin 3) : d a (d b f) x = fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    unfold d
    rw [fderiv_clm_apply hd (differentiableAt_const (axis b))]
    simp
  rw [hr,hr]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

variable {M : Vector}

theorem continuity (hm : ∀ i, ContDiff ℝ ∞ (comp M i)) (x : V) :
    div (curl M) x = 0 := by
  have hd (a i : Fin 3) : DifferentiableAt ℝ (d i (comp M a)) x := by
    exact (((hm a).fderiv_right (m := 1) (by simp)).differentiable (by simp) x).clm_apply
      (differentiableAt_const (axis i))
  have hs (i j a k b : Fin 3) :
      d i (fun y => d j (comp M a) y - d k (comp M b) y) x =
        d i (d j (comp M a)) x - d i (d k (comp M b)) x := by
    rw [d, fderiv_fun_sub (hd a j) (hd b k)]
    rfl
  unfold div
  change d 0 (fun y => d 1 (comp M 2) y - d 2 (comp M 1) y) x +
    d 1 (fun y => d 2 (comp M 0) y - d 0 (comp M 2) y) x +
    d 2 (fun y => d 0 (comp M 1) y - d 1 (comp M 0) y) x = 0
  rw [hs,hs,hs,mixed (hm 2) 0 1,mixed (hm 1) 0 2,mixed (hm 0) 1 2]
  ring

theorem term_integrable {f : Scalar} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin 3) : Integrable (fun x => x j * d i f x) := by
  refine Continuous.integrable_of_hasCompactSupport
    ((continuous_apply j).mul ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)) ?_
  exact HasCompactSupport.mul_left (hc.fderiv_apply ℝ (axis i))

theorem term {f : Scalar} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin 3) :
    (∫ x, x j * d i f x) = -(axis i j * ∫ x, f x) := by
  have he (x : V) : fderiv ℝ (fun y : V => y j) x (axis i) = axis i j := by
    rw [(hasFDerivAt_apply j x (𝕜 := ℝ)).fderiv]
    rfl
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hc
  rw [← integral_const_mul]
  rw [show (fun x => axis i j * f x) =
      (fun x => fderiv ℝ (fun y : V => y j) x (axis i) * f x) by simp_rw [he]]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (by simp_rw [he]; exact hi.const_mul _)
    (term_integrable hf hc i j)
    (((continuous_apply j).mul hf.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hc))
    (fun x _ => (hasFDerivAt_apply j x).differentiableAt)
    (fun x _ => hf.differentiable (by simp) x)

theorem component (M : Vector) (x : V) (i : Fin 3) :
    Forces.cross x (curl M x) i =
      ∑ j, (x j * d i (comp M j) x - x j * d j (comp M i) x) := by
  fin_cases i <;> simp [Forces.cross,curl,Fin.sum_univ_succ] <;> ring

theorem moment (hm : ∀ i, ContDiff ℝ ∞ (comp M i))
    (hc : ∀ i, HasCompactSupport (comp M i)) (i : Fin 3) :
    (1/2 : ℝ) * (∫ x, Forces.cross x (curl M x) i) = ∫ x, M x i := by
  simp_rw [component]
  have hi (i j k : Fin 3) := term_integrable (hm k) (hc k) i j
  have hw (j : Fin 3) : Integrable (fun x => x j * d i (comp M j) x -
      x j * d j (comp M i) x) := (hi i j j).sub (hi j j i)
  rw [integral_finsetSum _ (fun j _ => hw j)]
  have h (j : Fin 3) := integral_sub (hi i j j) (hi j j i)
  have ht (i j k : Fin 3) := term (hm k) (hc k) i j
  simp_rw [h,ht]
  fin_cases i <;> simp [Fin.sum_univ_succ,axis,comp] <;> ring

def magnetization {ι : Type*} (s : Finset ι) (b : ι → Body) (α κ : ℝ) : Vector :=
  fun x i => ∑ a ∈ s, (density (b a) α κ x).2 i

theorem ensemble_moment {ι : Type*} (s : Finset ι) (b : ι → Body) (α κ : ℝ) (i : Fin 3) :
    (1/2 : ℝ) * (∫ x, Forces.cross x (curl (magnetization s b α κ) x) i) =
      ∑ a ∈ s, (assigned (b a) α κ).2 i := by
  have h (a : ι) (j : Fin 3) :
      ContDiff ℝ ∞ (fun x => (density (b a) α κ x).2 j) ∧
      HasCompactSupport (fun x => (density (b a) α κ x).2 j) := by
    obtain ⟨hs,hc,_⟩ := translated (b a).cloud (b a).center
    exact ⟨hs.mul contDiff_const,HasCompactSupport.mul_right hc⟩
  have hm (j : Fin 3) : ContDiff ℝ ∞ (comp (magnetization s b α κ) j) :=
    ContDiff.sum fun a _ => (h a j).1
  have hc (j : Fin 3) : HasCompactSupport (comp (magnetization s b α κ) j) := by
    classical
    clear hm
    change HasCompactSupport (fun x => ∑ a ∈ s, (density (b a) α κ x).2 j)
    induction s using Finset.induction_on with
    | empty => simp [HasCompactSupport, tsupport, Function.support]
    | @insert a s ha ih =>
      simpa [Finset.sum_insert ha,Pi.add_def] using
        HasCompactSupport.add (h a j).2 ih
  rw [moment hm hc]
  unfold magnetization
  rw [integral_finsetSum _ (fun a _ =>
    (h a i).1.continuous.integrable_of_hasCompactSupport (h a i).2)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [density,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
    integral_mul_const,(translated _ _).2.2,one_mul]

end TriOctagon.BoundCurrent
