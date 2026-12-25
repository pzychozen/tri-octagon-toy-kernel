module

public import TriOctagon.AxialChecks
public import TriOctagon.Historical

/-! Exact real semantics of AX02 in source order, including both
matrix products in the independent congruence comparison. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialProgram
open Native AxialLedger

def diag (a : Site → ℝ) : Mat := fun i j => if i = j then a i else 0
def L : Mat := fun i j => if i = j then -2 else 1
def mm (a b : Mat) : Mat := fun i j => ∑ k, a i k * b k j

theorem diag_left (a : Site → ℝ) (m : Mat) (i j : Site) :
    mm (diag a) m i j = a i * m i j := by simp [mm,diag,ite_mul]

theorem diag_right (m : Mat) (a : Site → ℝ) (i j : Site) :
    mm m (diag a) i j = m i j * a j := by simp [mm,diag,mul_ite]

theorem L_dot (a : Site → ℝ) (i : Site) :
    ∑ j, L i j * a j = a (i-1) + a (i+1) - 2*a i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, L i j * a j = ∑ j ∈ Finset.univ.erase i, a j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [L,(Finset.mem_erase.mp hj).1.symm]
  rw [h,Historical.others]
  simp [L]
  ring

theorem L_left (m : Mat) : mm L m = left m := by
  funext i j
  exact L_dot (fun k => m k j) i

theorem L_right (m : Mat) : mm m L = right m := by
  funext i j
  unfold mm
  rw [← show ∑ k, L j k * m i k = right m i j from L_dot (m i) j]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm,show L k j = L j k by simp [L,eq_comm]]

def M (ε g : ℝ) (k : Wells 3) (x : Tri) : Mat := fun i j =>
  diag (fun _ => 1) i j + ε * diag (D k x) i j + g * L i j

theorem prestage (ε g : ℝ) (k : Wells 3) (x : Tri) (i : Site) :
    ∑ j, (M ε g k x i j : ℂ) * x j = pre ε g k x i := by
  have hl (j : Site) : (L i j : ℂ) = Historical.L i j := by simp [L,Historical.L,apply_ite Complex.ofReal]
  simp only [M,Complex.ofReal_add,Complex.ofReal_mul,hl,add_mul,Finset.sum_add_distrib]
  simp only [mul_assoc,← Finset.mul_sum,Historical.L_action]
  simp [diag,apply_ite Complex.ofReal,ite_mul,pre,D]
  ring

theorem multiply_left (ε g : ℝ) (k : Wells 3) (x : Tri) (m : Mat) (i j : Site) :
    mm (M ε g k x) m i j = m i j + ε*D k x i*m i j + g*left m i j := by
  simp only [mm,M,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  rw [← mm,← mm,← mm,diag_left,diag_left,L_left]
  ring

theorem multiply_right (ε g : ℝ) (k : Wells 3) (x : Tri) (m : Mat) (i j : Site) :
    mm m (M ε g k x) i j = m i j + ε*m i j*D k x j + g*right m i j := by
  simp only [mm,M,mul_add,Finset.sum_add_distrib,mul_left_comm (m i _) ε,
    mul_left_comm (m i _) g,← Finset.mul_sum]
  rw [← mm,← mm,← mm,diag_right,diag_right,L_right]
  ring

theorem congruence (ε g : ℝ) (k : Wells 3) (x : Tri) :
    mm (mm (M ε g k x) (A x)) (M ε g k x) = A (pre ε g k x) := by
  rw [show A (pre ε g k x) = A x + amplitude ε g k x by rw [← five, add_sub_cancel]]
  funext i j
  simp only [multiply_right,right,multiply_left,Pi.add_apply,amplitude,left]
  ring

/-- The five amplitude and two phase terms in their recorded order. -/
def terms (ε g l : ℝ) (k : Wells 3) (x : Tri) (i j : Site) : Fin 7 → ℝ :=
  let d := diag (D k x)
  let a := A x
  let v := pre ε g k x
  ![ε * (mm d a i j + mm a d i j),
    g * (mm L a i j + mm a L i j),
    (ε * ε) * mm (mm d a) d i j,
    (ε * g) * (mm (mm d a) L i j + mm (mm L a) d i j),
    (g * g) * mm (mm L a) L i j,
    A v i j * (Real.cos (angle l v i j) - 1),
    S v i j * Real.sin (angle l v i j)]

def dot (w a : Fin 7 → ℝ) : ℝ := ∑ t, w t * a t

theorem predict (ε g l : ℝ) (k : Wells 3) (x : Tri) (i j : Site) :
    A x i j + dot 1 (terms ε g l k x i j) = A (step ε g l k x) i j := by
  have h := congrFun (congrFun (seven ε g l k x) i) j
  simp only [Pi.sub_apply,change,Pi.add_apply,amplitude,phaseTerms] at h
  rw [← sub_add_cancel (A (step ε g l k x) i j) (A x i j),h]
  simp [dot,terms,Fin.sum_univ_succ,L_left,L_right,right,left,diag_right,diag_left]
  ring

end TriOctagon.AxialProgram
