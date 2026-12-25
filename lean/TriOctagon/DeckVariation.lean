module

public import TriOctagon.Cover
public import TriOctagon.ZeroStratum
public import TriOctagon.Floquet
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Paper A §7. The real normal Jacobian at a repeated state and the
ordered derivative over a full regular period. -/
@[expose] public section
noncomputable section
namespace TriOctagon.DeckVariation
open Native Cover Floquet
open scoped ComplexConjugate

abbrev X := State 12
abbrev EndX := X →L[ℝ] X

theorem smooth_step (ε g l : ℝ) (k : Wells 12) {x : X}
    (h : ∀ i, pre ε g k x i ≠ 0) : DifferentiableAt ℝ (step ε g l k) x := by
  have hv (i : ZMod 12) : DifferentiableAt ℝ (fun y => pre ε g k y i) x := by
    simp only [pre,lap,← Complex.ofReal_pow]
    have hd : DifferentiableAt ℝ (fun y : X => ((‖y i‖^2:ℝ):ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        ((differentiableAt_apply i x).norm_sq ℂ)
    fun_prop
  have hn (i : ZMod 12) : DifferentiableAt ℝ (fun y => (‖pre ε g k y i‖:ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ((hv i).norm ℂ (h i))
  have hp (i j : ZMod 12) : DifferentiableAt ℝ
      (fun y => pair (pre ε g k y i) (pre ε g k y j)) x := by
    have ht : DifferentiableAt ℝ (fun y =>
        ((pre ε g k y j * conj (pre ε g k y i) /
          ((‖pre ε g k y j‖:ℂ)*(‖pre ε g k y i‖:ℂ)))^3).im) x := by
      simp only [div_eq_mul_inv]
      exact Complex.imCLM.differentiableAt.comp x
        ((((hv j).mul (Complex.conjCLE.differentiableAt.comp x (hv i))).mul
          (((hn j).mul (hn i)).inv (by simp [h]))).pow 3)
    apply ht.congr_of_eventuallyEq
    filter_upwards [(hv i).continuousAt.eventually_ne (h i),
      (hv j).continuousAt.eventually_ne (h j)] with y hy hz
    exact Coherence.pair_gram hy hz
  rw [differentiableAt_pi]
  intro i
  have hd : DifferentiableAt ℝ (fun y => Native.kick l (pre ε g k y) i) x :=
    (differentiableAt_const l).mul ((hp i (i-1)).add (hp i (i+1)))
  exact (hv i).mul ((Complex.ofRealCLM.differentiableAt.comp x hd).mul
    (differentiableAt_const Complex.I)).cexp

def shift : EndX :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (i+3))

theorem shift_apply (x : X) (i : ZMod 12) : shift x i = x (i+3) := rfl

theorem repeated {B : Type} (x : ZMod 3 → B) (i : ZMod 12) :
    pull 12 x (i+3) = pull 12 x i := by
  rw [pull_eq (by decide : 3 ∣ 12)]
  simp [show ZMod.cast (3 : ZMod 12) = (0:ZMod 3) by decide]

theorem covariance (ε g l : ℝ) (k : Wells 3) :
    step ε g l (pull 12 k) ∘ shift = shift ∘ step ε g l (pull 12 k) := by
  have hp (x : X) : pre ε g (pull 12 k) (shift x) = shift (pre ε g (pull 12 k) x) := by
    funext i
    simp only [shift_apply,pre,lap,repeated,show i-1+3 = i+3-1 by ring,
      show i+1+3 = i+3+1 by ring]
  funext x i
  simp only [Function.comp_apply,step,hp,sync,kick,shift_apply,
    show i-1+3 = i+3-1 by ring,show i+1+3 = i+3+1 by ring]

theorem commutes (ε g l : ℝ) (k : Wells 3) (x : State 3) (D : EndX)
    (h : HasFDerivAt (step ε g l (pull 12 k)) D (pull 12 x)) (u : X) :
    D (shift u) = shift (D u) := by
  have he : shift (pull 12 x) = pull 12 x := funext (repeated x)
  have hh : HasFDerivAt (step ε g l (pull 12 k)) D (shift (pull 12 x)) := he.symm ▸ h
  have hd := hh.comp (pull 12 x) shift.hasFDerivAt
  rw [covariance] at hd
  exact DFunLike.congr_fun (hd.unique (shift.hasFDerivAt.comp _ h)) u

/-- Kernel of four times the deck average, i.e. the full real transverse space. -/
def normal : Submodule ℝ X :=
  LinearMap.ker (1 + shift + shift * shift + shift * (shift * shift) : EndX).toLinearMap

theorem normal_iff (u : X) :
    u ∈ normal ↔ u + shift u + shift (shift u) + shift (shift (shift u)) = 0 := Iff.rfl

theorem normal_preserved (D : EndX) (h : ∀ u, D (shift u) = shift (D u)) :
    ∀ u ∈ normal, D u ∈ normal := by
  intro u hu
  rw [normal_iff] at hu ⊢
  simpa only [map_add,h,map_zero] using congrArg D hu

structure Orbit where
  ε : ℝ
  g : ℝ
  l : ℝ
  k : Wells 3
  x : State 3
  p : ℕ
  pos : 0 < p
  periodic : (step ε g l k)^[p] x = x
  regular : ∀ n : ℕ, ∀ i, pre ε g k ((step ε g l k)^[n] x) i ≠ 0

variable (o : Orbit)
def F := step o.ε o.g o.l (pull 12 o.k)
def atTime (n : ℕ) := (F o)^[n] (pull 12 o.x)
def D (n : ℕ) := fderiv ℝ (F o) (atTime o n)

theorem atTime_eq (n : ℕ) :
    atTime o n = pull 12 ((step o.ε o.g o.l o.k)^[n] o.x) := twelve _ _ _ _ _ _

theorem actual (n : ℕ) : HasFDerivAt (F o) (D o n) (atTime o n) := by
  apply DifferentiableAt.hasFDerivAt
  apply smooth_step
  rw [atTime_eq,pre_cover (by decide : 3 ∣ 12)]
  exact fun i => o.regular n _

theorem preserved (n : ℕ) : ∀ u ∈ normal, D o n u ∈ normal := by
  apply normal_preserved
  have ht := actual o n
  rw [atTime_eq] at ht
  exact commutes _ _ _ _ _ _ ht

def J (n : ℕ) : normal →L[ℝ] normal := (D o n).restrict (preserved o n)

theorem periodic_J (n : ℕ) : J o (o.p+n) = J o n := by
  have he : atTime o (o.p+n) = atTime o n := by
    rw [atTime_eq,atTime_eq,Nat.add_comm,Function.iterate_add_apply,o.periodic]
  have hd : D o (o.p+n) = D o n := by unfold D; rw [he]
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  exact DFunLike.congr_fun hd (v : X)

theorem total_derivative (n : ℕ) :
    HasFDerivAt ((F o)^[n]) (transfer (D o) n) (pull 12 o.x) := by
  induction n with
  | zero => exact hasFDerivAt_id _
  | succ n ih =>
    rw [Function.iterate_succ',transfer]
    exact (actual o n).comp (f := (F o)^[n]) (pull 12 o.x) ih

theorem normal_derivative (n : ℕ) (u : normal) :
    fderiv ℝ ((F o)^[n]) (pull 12 o.x) u = (transfer (J o) n u : X) := by
  rw [(total_derivative o n).fderiv]
  induction n with
  | zero => rfl
  | succ n ih => rw [transfer,transfer,mul_apply_eq_comp,ih]; rfl

theorem stable_orbit (h : radius (transfer (J o) o.p) < 1) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ j < o.p, ‖transfer (J o) (o.p*n+j)‖ ≤ C * q^n :=
  stable (periodic_J o) h

theorem unstable_orbit (h : 1 < radius (transfer (J o) o.p)) :
    ∃ q : ℝ, 1 < q ∧ ∀ᶠ n : ℕ in Filter.atTop, q^n < ‖transfer (J o) (o.p*n)‖ :=
  unstable (periodic_J o) h

end TriOctagon.DeckVariation
