module

public import TriOctagon.PassiveContract
public import TriOctagon.Snapshot

/-! Exact counterparts of the seven axial_snapshot diagnostics and the
two independent algebraic checks in axial_source_budget. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialChecks
open Native Readouts AxialLedger

def component (x : Tri) (i : Site) := A x (i+1) (i-1)
def skew (x : Tri) : Mat := fun i j =>
  if i = j then 0 else if j = i+1 then -component x (i-1) else component x (i+1)

def liftW (x : Tri) (i : Site) :=
  let p := if i = 1 then wx x else
    -wx x/2 + (if i = 0 then -1 else 1)*Real.sqrt 3*wy x/2
  2/3*p + gamma x/3

def minor (m : Mat) (i j : Site) := m i i*m j j - m i j*m j i
def planeMass (m : Mat) := minor m 0 1 + minor m 0 2 + minor m 1 2
def attachZ (x : Tri) : ℝ := 0*cA x + 0*cB x + 0*cC x

private theorem cases3 (i : Site) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem cross (x : Tri) : A x + skew x = 0 := by
  funext i j
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    simp only [Pi.add_apply,Pi.zero_apply,skew,component,A,area] <;>
    simp only [↓reduceIte,show (1:Site) ≠ 0 by decide,show (0:Site) ≠ 1 by decide,
      show (0:Site)-1 = 2 by decide,show (0:Site)+1 = 1 by decide,
      show (1:Site)-1 = 0 by decide,show (1:Site)+1 = 2 by decide,
      show (2:Site)-1 = 1 by decide,show (2:Site)+1 = 0 by decide,
      show (2:Site) ≠ 1 by decide, show (1:Site) ≠ 2 by decide,
      show (2:Site) ≠ 0 by decide, show (0:Site) ≠ 2 by decide] <;> ring

theorem orthogonal (x : Tri) (i : Site) : ∑ j, S x i j * component x j = 0 := by
  have he : (Finset.univ : Finset Site) = {0,1,2} := by decide
  rw [he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  change S x i 0*cA x + (S x i 1*cB x + S x i 2*cC x) = 0
  simp [S,cA,cB,cC,area]
  ring

theorem rebuild (x : Tri) (i : Site) : liftW x i = component x i := by
  obtain ⟨a,b,c⟩ := reconstruct x
  rcases cases3 i with rfl|rfl|rfl
  · change liftW x 0 = cA x
    simp [liftW]
    linarith only [a]
  · change liftW x 1 = cB x
    simp [liftW]
    linarith only [b]
  · change liftW x 2 = cC x
    simp [liftW, show (2:Site) ≠ 1 by decide,show (2:Site) ≠ 0 by decide]
    linarith only [c]

theorem gram_check (x : Tri) : planeMass (S x) = chiralSq x := by
  simp [planeMass,minor,S,chiralSq,cA,cB,cC,area]
  ring

theorem snapshot (x : Tri) :
    A x + skew x = 0 ∧ (∀ i, ∑ j, S x i j * component x j = 0) ∧
    (∀ i, liftW x i - component x i = 0) ∧ attachZ x = 0 ∧
    planeMass (S x) - chiralSq x = 0 ∧
    intensity x^2 - (bilinear x).re^2 - (bilinear x).im^2 - 4*chiralSq x = 0 ∧
    chiralSq x - (2*axialSq x + gamma x^2)/3 = 0 := by
  refine ⟨cross x,orthogonal x,fun i => sub_eq_zero.mpr (rebuild x i),
    by simp [attachZ],sub_eq_zero.mpr (gram_check x),?_,?_⟩
  · rw [gram_bilinear,Complex.normSq_apply]
    ring
  · linarith only [axial_accounting x]

/-- Apply I + εD + gL on the right, then on the left. -/
def congruence (ε g : ℝ) (k : Wells 3) (x : Tri) : Mat :=
  let a := A x
  let b : Mat := fun i j => a i j + ε*a i j*D k x j + g*right a i j
  fun i j => b i j + ε*D k x i*b i j + g*left b i j

theorem congruent (ε g : ℝ) (k : Wells 3) (x : Tri) :
    congruence ε g k x = A x + amplitude ε g k x := by
  funext i j
  simp only [congruence,left,amplitude,Pi.add_apply]
  ring

theorem budget (ε g l : ℝ) (k : Wells 3) (x : Tri) :
    let v := pre ε g k x
    let m := PassiveContract.forecast ε g l k x
    congruence ε g k x = A v ∧
    (∀ i j, m i j = A v i j * Real.cos (angle l v i j) + S v i j * Real.sin (angle l v i j)) ∧
    (read m = read (A (step ε g l k x))) := by
  dsimp only
  rw [congruent,← five,add_sub_cancel, PassiveContract.exact_forecast]
  exact ⟨rfl,fun i j => (pair_rotation l _ i j).1,rfl⟩

end TriOctagon.AxialChecks
