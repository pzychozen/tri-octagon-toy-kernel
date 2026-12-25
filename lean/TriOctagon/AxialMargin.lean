module

public import TriOctagon.AxialRecenter

/-! A sufficient sign check for the existing sum of separately evaluated
AX01 areas. Its margin uses rounded products and reported values only.
This criterion is distinct from the recentered comparison calculation. -/
@[expose] public section
noncomputable section
namespace TriOctagon.AxialGrid
open AxialLedger Readouts

theorem onsite (k : Native.Wells 3) (v : Tri) (i : Site) :
    k i - S v i i = D k v i := by
  rw [D,← Complex.normSq_eq_norm_sq]
  simp [S,Complex.normSq_apply]

def prod (v : Tri) (i j : Site) := (v i).re * (v j).im

def validPair (q : ℝ) (R : ℝ → ℝ) (v : Tri) (i j : Site) :=
  Accepted q R (prod v i j) ∧ Accepted q R (prod v j i) ∧
  Accepted q R (R (prod v i j) - R (prod v j i))

def cost (R : ℝ → ℝ) (v : Tri) (i j : Site) :=
  |R (prod v i j)| + |R (prod v j i)| + |report R v i j|

def budget (R : ℝ → ℝ) (v : Tri) :=
  cost R v 1 2 + cost R v 2 0 + cost R v 0 1 + |observed R v|

def validSum (q : ℝ) (R : ℝ → ℝ) (v : Tri) :=
  validPair q R v 1 2 ∧ validPair q R v 2 0 ∧ validPair q R v 0 1 ∧
  Accepted q R (report R v 1 2 + report R v 2 0 + report R v 0 1)

theorem sum_error {q : ℝ} {R : ℝ → ℝ} (h : Rounds q R) (v : Tri)
    (hv : validSum q R v) : |observed R v - gamma v| * 2^53 ≤ budget R v := by
  have f (i j : Site) (ht : validPair q R v i j) :
      |report R v i j - A v i j| * 2^53 ≤ cost R v i j :=
    area_error h v i j ht.1 ht.2.1 ht.2.2
  obtain ⟨ha,hb,hc,hd⟩ := hv
  let a := report R v 1 2 - A v 1 2
  let b := report R v 2 0 - A v 2 0
  let c := report R v 0 1 - A v 0 1
  let d := observed R v - (report R v 1 2 + report R v 2 0 + report R v 0 1)
  have he : observed R v - gamma v = a + b + c + d := by
    simp only [a,b,c,d,gamma,A,cA,cB,cC]
    ring
  have hi : |a+b+c+d| ≤ |a|+|b|+|c|+|d| := by
    linarith only [abs_add_le (a+b+c) d,abs_add_le (a+b) c,abs_add_le a b]
  rw [he]
  apply (mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^53)).trans
  rw [add_mul,add_mul,add_mul]
  exact add_le_add (add_le_add (add_le_add (f 1 2 ha) (f 2 0 hb)) (f 0 1 hc)) (h.bound hd)

theorem reliable {q : ℝ} {R : ℝ → ℝ} (h : Rounds q R) (v : Tri)
    (hv : validSum q R v) (margin : budget R v < |observed R v| * 2^53) :
    0 < observed R v * gamma v := by
  have ht := lt_of_mul_lt_mul_right ((sum_error h v hv).trans_lt margin) (by positivity)
  have he := abs_lt.mp ht
  rcases le_total 0 (observed R v) with hp|hn
  · rw [abs_of_nonneg hp] at he
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_nonpos hn] at he
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

end TriOctagon.AxialGrid
