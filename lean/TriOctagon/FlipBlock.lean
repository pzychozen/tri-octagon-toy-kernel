module

public import TriOctagon.FlipResult

/-! Symmetric imaginary compression in the prescribed M2 chart. -/
@[expose] public section
noncomputable section
namespace TriOctagon.FlipJet
open FlipArithmetic

theorem val_sqrt (x : U) (z : E) : val x z.sqrt = Real.sqrt (val x z) := rfl

private theorem block {a b d t p r l q s : ℝ}
    (ht : t^2 = (a-d)^2+4*b^2) (hp : p = (a+d+t)/2) (hr : r = (a+d-t)/2)
    (hl : l^2 = b^2+(p-a)^2) (hn : l ≠ 0) (hq : q = b / l) (hs : s = (p-a)/l) :
    q^2 + s^2 = 1 ∧ a*q + b*s = p*q ∧ b*q + d*s = p*s ∧
    -a*s + b*q = -r*s ∧ -b*s + d*q = r*q := by
  have htr : p + r = a + d := by linarith only [hp,hr]
  have h₁ : b^2 + d*(p-a) = p*(p-a) := by
    rw [hp]
    linear_combination -ht/4
  rw [hq,hs]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp
  · linarith only [hl]
  · ring
  · linarith only [h₁]
  · linear_combination h₁ + (p-a)*htr
  · linear_combination -b*htr

/-- The first column is (q₁,q₂), the second is its positive quarter-turn. -/
theorem eigensystem {x : U} (h : Host x) :
    val x q₁ ^ 2 + val x q₂ ^ 2 = 1 ∧
    val x K₁₁*val x q₁ + val x K₁₂*val x q₂ = val x m₁*val x q₁ ∧
    val x K₁₂*val x q₁ + val x K₂₂*val x q₂ = val x m₁*val x q₂ ∧
    -val x K₁₁*val x q₂ + val x K₁₂*val x q₁ = -val x m₂*val x q₂ ∧
    -val x K₁₂*val x q₂ + val x K₂₂*val x q₁ = val x m₂*val x q₁ := by
  have hn : 0 < val x length := by
    simpa using (bound h (by decide +kernel : cert length 0 10000000000000)).1
  refine block (t := val x Δ) ?_ ?_ ?_ ?_ hn.ne' ?_ ?_
  · rw [Δ,val_sqrt,val_add,val_mul,val_nat,sq,sq,val_mul,val_mul,val_sub]
    simp only [← pow_two]
    norm_num
    apply Real.sq_sqrt
    positivity
  · rw [m₁,val_div,val_add,val_add,val_nat]
    norm_num
  · rw [m₂,val_div,val_sub,val_add,val_nat]
    norm_num
  · rw [length,val_sqrt,val_add,sq,sq,val_mul,val_mul,val_sub]
    simp only [← pow_two]
    apply Real.sq_sqrt
    positivity
  · rw [q₁,val_div]
  · rw [q₂,val_div,val_sub]

def basisE (b : Bool) := if b then v₂ else v₁

theorem basis_real (x : U) (b : Bool) (i : Site) :
    val x (basisE b i) = BranchChart.basis x b i := by
  have ha : val x a = BranchChart.a x := by
    simp only [a,val_sqrt,val_add,sq,val_mul,u,val_coord,BranchChart.a,pow_two]
  have hr : val x rad = BranchChart.r x := by
    simp only [rad,val_sqrt,dot,sum,val_add,val_mul,u,val_coord,BranchChart.r,pow_two]
  cases b <;> simp only [basisE,Bool.false_eq_true,↓reduceIte,v₁,v₂,BranchChart.basis]
  all_goals split_ifs <;> simp only [val_div,val_neg,val_mul,val_zero,sq,ha,hr,u,val_coord,pow_two]

theorem pos {x : U} (h : Host x) (i : Site) : 0 < x i := by
  have hc := (by decide +kernel : ∀ j : Site, cert (u j) 0 30000000000000) i
  simpa [u] using (bound h hc).1

def Mu (x y : U) : U := fun i => val x (diag i)*y i + (1/5)*sumR y
def imagBlock (x : U) (l : ℝ) (y : U) : U := fun i =>
  let f := fun j => Mu x y j / x j
  x i * (f i + 3*l*(sumR f - 3*f i))

theorem compression {x : U} (h : Host x) (l : ℝ) (b e : Bool) :
    BranchChart.dot (BranchChart.basis x b) (imagBlock x l (BranchChart.basis x e)) =
    (1-9*l) * val x (dot (basisE b) (M (basisE e))) := by
  obtain ⟨_,_,_,h₁,h₂⟩ := BranchChart.orthogonal (pos h 0)
  have h0 : BranchChart.dot x (BranchChart.basis x b) = 0 := by cases b; exact h₁; exact h₂
  let y := BranchChart.basis x e
  let g₀ := sumR (fun j => Mu x y j / x j)
  have hj (i : Site) : imagBlock x l y i = (1-9*l)*Mu x y i + 3*l*g₀*x i := by
    change x i * (Mu x y i/x i + 3*l*(g₀ - 3*(Mu x y i/x i))) = _
    have hn := pos h i
    field_simp
    ring
  have hm (i : Site) : val x (M (basisE e) i) = Mu x y i := by
    simp only [M,val_add,val_mul,sum,g_val,basis_real,Mu,sumR,y]
  change BranchChart.dot _ (imagBlock x l y) = _
  unfold BranchChart.dot at h0 ⊢
  simp only [dot,sum,val_add,val_mul,hm,hj,basis_real]
  linear_combination 3*l*g₀*h0

end TriOctagon.FlipJet
