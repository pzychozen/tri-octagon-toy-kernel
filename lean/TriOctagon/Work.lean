module

public import TriOctagon.Readouts
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Positivity

/-!
# GM01: projection, independent phases and the missing work

The mechanical state, field dictionary and gravitational coupling in this
file are explicit additional choices. No such variables are added to F.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Work
open Readouts Native

def extend {X Y : Type} (F : X → X) (H : X → Y → Y) (p : X × Y) := (F p.1, H p.1 p.2)

theorem projection {X Y : Type} (F : X → X) (H : X → Y → Y) (p : X × Y) (n : ℕ) :
    ((extend F H)^[n] p).1 = F^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',extend,Function.iterate_succ_apply',ih]

theorem underdetermination (F : Triad → Triad) :
    ∃ H K : Triad → ℝ → ℝ, extend F H ≠ extend F K ∧
      ∀ p n, ((extend F H)^[n] p).1 = ((extend F K)^[n] p).1 := by
  refine ⟨fun _ z => z,fun _ z => z+1,?_,fun p n => by rw [projection,projection]⟩
  intro he
  have h := congrArg Prod.snd (congrFun he (0,0))
  norm_num [extend] at h

def phase (d x : Triad) : Triad := fun i => d i * x i

theorem graph_commutator (d x : Triad) (i : ZMod 3) :
    lap (phase d x) i - phase d (lap x) i =
      (d (i-1)-d i)*x (i-1) + (d (i+1)-d i)*x (i+1) := by
  unfold phase lap
  ring

theorem prestage_commutator (d x : Triad) (hd : ∀ i, ‖d i‖ = 1)
    (eps g : ℝ) (k : Wells 3) (i : ZMod 3) :
    pre eps g k (phase d x) i - phase d (pre eps g k x) i =
      g * (lap (phase d x) i - phase d (lap x) i) := by
  simp only [pre,phase,norm_mul,hd,one_mul]
  ring

def flipFirst : Triad := fun i => if i = 0 then -1 else 1

theorem independent_phase_failure (eps : ℝ) {g : ℝ} (hg : g ≠ 0) (k : Wells 3) :
    (∀ i, ‖flipFirst i‖ = 1) ∧
    pre eps g k (phase flipFirst 1) ≠ phase flipFirst (pre eps g k 1) := by
  have hd : ∀ i, ‖flipFirst i‖ = 1 := by intro i; unfold flipFirst; split <;> simp
  refine ⟨hd,?_⟩
  intro he
  have h := prestage_commutator flipFirst 1 hd eps g k 0
  rw [he,sub_self,graph_commutator] at h
  have ht : (0:ZMod 3)-1 ≠ 0 := by decide
  norm_num [flipFirst,ht,hg] at h

/-- Gaussian localization with r=(x,y,z), the other coordinates frozen. -/
def gaussian (x y z : ℝ) := Real.exp (-(x^2+y^2+z^2))

theorem gaussian_partial (b w x y z : ℝ) :
    deriv (fun t => b*w*gaussian t y z) x = -2*b*w*x*gaussian x y z := by
  have h := (((((hasDerivAt_id' x).pow 2).add_const (y^2)).add_const (z^2)).neg.exp).const_mul (b*w)
  unfold gaussian
  refine h.deriv.trans ?_
  norm_num
  ring

def divergence (b u v w x y z : ℝ) :=
  deriv (fun t => b*u*gaussian t y z) x + deriv (fun t => b*v*gaussian t x z) y +
  deriv (fun t => b*w*gaussian t x y) z

theorem localized_divergence (b u v w x y z : ℝ) :
    divergence b u v w x y z = -2*b*(u*x+v*y+w*z)*gaussian x y z := by
  unfold divergence
  rw [gaussian_partial,gaussian_partial,gaussian_partial]
  unfold gaussian
  rw [show y^2+x^2+z^2=x^2+y^2+z^2 by ring, show z^2+x^2+y^2=x^2+y^2+z^2 by ring]
  ring

theorem divergence_ne_zero {b u v w x y z : ℝ} (hb : b ≠ 0) (hw : u*x+v*y+w*z ≠ 0) :
    divergence b u v w x y z ≠ 0 := by
  rw [localized_divergence]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb) hw) (Real.exp_ne_zero _)

def realStep (i : ZMod 3) : ℝ :=
  if i = 0 then 9999/10000 else if i = 1 then 1 else 10001/10000

def afterReal : Triad := fun i => realStep i

theorem real_witness (l : ℝ) :
    step (1/10) (1/60) l npcWells 1 = afterReal := by
  have hp : pre (1/10) (1/60) npcWells 1 = afterReal := by
    funext i
    simp [pre,lap,npcWells,afterReal,realStep]
    split_ifs <;> push_cast <;> ring
  have ha (i : ZMod 3) : (afterReal i).arg = 0 := by
    apply Complex.arg_ofReal_of_nonneg
    unfold realStep
    split_ifs <;> norm_num
  rw [step,hp]
  funext i
  simp [sync,kick,pair,ha]

theorem silent_start : wx (1 : Triad) = 0 ∧ wy (1 : Triad) = 0 ∧
    wx afterReal = 0 ∧ wy afterReal = 0 := by
  simp [wx,wy,cA,cB,cC,area,afterReal]

def mass (m α : ℝ) (x : Triad) := m + α*intensity x
def gravity (G r a b : ℝ) := -G/r * a*b

theorem real_mass (m α : ℝ) :
    mass m α 1 = m+3*α ∧ mass m α afterReal = m+3*α+α/50000000 := by
  have h := intensity_drift 0
  change intensity (step _ _ _ _ 1) - intensity (1 : Triad) = _ at h
  rw [real_witness] at h
  have hi : intensity 1 = 3 := by norm_num [intensity]
  unfold mass
  rw [hi,show intensity afterReal = 3+1/50000000 by linarith]
  constructor <;> ring

theorem gravity_change (G r M b : ℝ) :
    gravity G r (M+b) (M+b) - gravity G r M M = -G/r * (2*M*b+b^2) := by
  unfold gravity
  ring

/-- Any correction K computed only from identical before/after states
is the same for the two placements. -/
theorem no_state_correction {m α G r s : ℝ} (hm : 0 ≤ m) (ha : 0 < α) (hg : 0 < G)
    (hr : 0 < r) (hs : 0 < s) (hne : r ≠ s) (K : ℝ) :
    let δ := fun d => gravity G d (mass m α afterReal) (mass m α afterReal) -
      gravity G d (mass m α 1) (mass m α 1)
    ¬ (K + δ r = 0 ∧ K + δ s = 0) := by
  dsimp only
  rw [(real_mass m α).1,(real_mass m α).2,gravity_change,gravity_change]
  rintro ⟨h₁,h₂⟩
  have hp : 0 < 2*(m+3*α)*(α/50000000)+(α/50000000)^2 := by positivity
  have he : -G/r = -G/s := (mul_left_inj' hp.ne').mp (by linarith)
  rw [div_eq_div_iff hr.ne' hs.ne'] at he
  exact hne ((mul_right_inj' (neg_ne_zero.mpr hg.ne')).mp he.symm)

def well (k u : ℝ) := u^2/4 - k*u/2

def potential (x : Triad) :=
  (1:ℝ)/10 * (well (npcWells 0) (Complex.normSq (x 0)) +
    well (npcWells 1) (Complex.normSq (x 1)) + well (npcWells 2) (Complex.normSq (x 2))) +
    (1:ℝ)/120 * (Complex.normSq (x 0-x 1)+Complex.normSq (x 1-x 2)+Complex.normSq (x 2-x 0))

theorem native_potential_change (l : ℝ) :
    potential (step (1/10) (1/60) l npcWells 1) - potential 1 =
      -3499999999/200000000000000000 := by
  rw [real_witness]
  have h₀ : (2 : ZMod 3) ≠ 0 := by decide
  have h₁ : (2 : ZMod 3) ≠ 1 := by decide
  norm_num [potential,well,npcWells,afterReal,realStep,h₀,h₁,Complex.normSq_apply]

end TriOctagon.Work
