module

public import TriOctagon.Readouts
public import TriOctagon.ZeroStratum

/-! Paper G §3 and the mathematical prediction in the K0 passive
observation contract. Inputs are exact triad states and real coefficients. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialLedger
open Native Readouts Coherence
open scoped ComplexConjugate

abbrev Site := ZMod 3
abbrev Tri := State 3
abbrev Mat := Site → Site → ℝ

def A (x : Tri) : Mat := fun i j => area (x i) (x j)
def S (x : Tri) : Mat := fun i j => (conj (x i)*x j).re
def D (k : Wells 3) (x : Tri) (i : Site) := k i - ‖x i‖^2
def left (m : Mat) : Mat := fun i j => m (i-1) j + m (i+1) j - 2*m i j
def right (m : Mat) : Mat := fun i j => m i (j-1) + m i (j+1) - 2*m i j

theorem lap_left (x : Tri) (i j : Site) :
    left (A x) i j = area (lap x i) (x j) := by
  simp [left,A,area,lap]
  ring

theorem lap_right (x : Tri) (i j : Site) :
    right (A x) i j = area (x i) (lap x j) := by
  simp [right,A,area,lap]
  ring

theorem lap_both (x : Tri) (i j : Site) :
    left (right (A x)) i j = area (lap x i) (lap x j) := by
  simp only [left,lap_right]
  generalize lap x j = v
  simp [area,lap]
  ring

/-- The five terms are ε(DA+AD), g(LA+AL), ε²DAD,
εg(DAL+LAD), g²LAL. Here L is the symmetric triad Laplacian. -/
def amplitude (ε g : ℝ) (k : Wells 3) (x : Tri) : Mat := fun i j =>
  ε*(D k x i*A x i j + A x i j*D k x j) +
  g*(left (A x) i j + right (A x) i j) +
  ε^2*(D k x i*A x i j*D k x j) +
  ε*g*(D k x i*right (A x) i j + left (A x) i j*D k x j) +
  g^2*left (right (A x)) i j

private theorem expand (ε g a b : ℝ) (u v w z : ℂ) :
    area (u+ε*u*a+g*w) (v+ε*v*b+g*z) - area u v =
    ε*(a*area u v+area u v*b)+g*(area w v+area u z)+ε^2*(a*area u v*b)+
    ε*g*(a*area u z+area w v*b)+g^2*area w z := by
  simp [area]
  ring

theorem five (ε g : ℝ) (k : Wells 3) (x : Tri) :
    A (pre ε g k x) - A x = amplitude ε g k x := by
  funext i j
  simp only [Pi.sub_apply,amplitude,lap_both,lap_left,lap_right]
  simpa only [A,pre,D,Complex.ofReal_sub,Complex.ofReal_pow] using
    expand ε g (D k x i) (D k x j) (x i) (x j) (lap x i) (lap x j)

def angle (l : ℝ) (v : Tri) (i j : Site) := kick l v j - kick l v i

theorem pair_rotation (l : ℝ) (v : Tri) (i j : Site) :
    A (sync l v) i j = A v i j * Real.cos (angle l v i j) +
      S v i j * Real.sin (angle l v i j) ∧
    S (sync l v) i j = S v i j * Real.cos (angle l v i j) -
      A v i j * Real.sin (angle l v i j) := by
  have ha (x : Tri) : A x i j = (raw x j i).im := by
    rw [A,area_conj_mul,raw,mul_comm]
  have hs (x : Tri) : S x i j = (raw x j i).re := by rw [S,raw,mul_comm]
  simp only [ha,hs,entry_kick,cis,Complex.mul_im,Complex.mul_re,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,angle]
  constructor <;> first | trivial | ring1

def phaseTerms (l : ℝ) (v : Tri) : Mat := fun i j =>
  A v i j * (Real.cos (angle l v i j) - 1) + S v i j * Real.sin (angle l v i j)

theorem two (l : ℝ) (v : Tri) : A (sync l v) - A v = phaseTerms l v := by
  funext i j
  rw [Pi.sub_apply,Pi.sub_apply,phaseTerms,(pair_rotation l v i j).1]
  ring

/-- The observer evaluates this expression without a successor sample. -/
def change (ε g l : ℝ) (k : Wells 3) (x : Tri) : Mat :=
  amplitude ε g k x + phaseTerms l (pre ε g k x)

theorem seven (ε g l : ℝ) (k : Wells 3) (x : Tri) :
    A (step ε g l k x) - A x = change ε g l k x := by
  rw [change,← five,← two,step]
  abel

def read (m : Mat) :=
  (m 1 2,m 2 0,m 0 1, m 2 0-(m 1 2 + m 0 1)/2,
    Real.sqrt 3*(m 0 1 - m 1 2)/2, m 1 2 + m 2 0 + m 0 1)

theorem linear (m n : Mat) : read (m+n) = read m + read n := by
  simp [read,Prod.ext_iff]
  repeat' first | constructor | ring1

theorem prediction (ε g l : ℝ) (k : Wells 3) (x : Tri) :
    let y := step ε g l k x
    read (A x) + read (change ε g l k x) =
      (cA y,cB y,cC y,wx y,wy y,gamma y) := by
  rw [← linear,← seven,add_sub_cancel]
  rfl

end TriOctagon.AxialLedger
