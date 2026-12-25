module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact SIM03 identities on the observed velocities and impulses. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Speed

abbrev Vec := Fin 3 → ℝ
def b (s : ℝ) := 1 + Real.log (1+s)
def d (x : ℝ) := x / b |x|
def D (x : Vec) : Vec := fun i => d (x i)
def sq (x : Vec) := ∑ i, (x i)^2
def norm (x : Vec) := Real.sqrt (sq x)
def alignment (v a : Vec) := 2 * ∑ i, v i * a i
def loss (w : Vec) := sq w - sq (D w)

theorem b_one {s : ℝ} (h : 0 ≤ s) : 1 ≤ b s := by
  have := Real.log_nonneg (show 1 ≤ 1+s by linarith)
  unfold b
  linarith

theorem b_pos {s : ℝ} (h : 0 ≤ s) : 0 < b s := lt_of_lt_of_le zero_lt_one (b_one h)

theorem norm_sq (x : Vec) : norm x ^ 2 = sq x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem norm_nn (x : Vec) : 0 ≤ norm x := Real.sqrt_nonneg _

theorem square_change (v a : Vec) : sq (v+a) = sq v + sq a + alignment v a := by
  unfold sq alignment
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

theorem square_balance (v a : Vec) :
    sq (D (v+a)) - sq v = sq a + alignment v a - loss (v+a) := by
  unfold loss
  rw [square_change]
  ring

theorem stable_loss (w : Vec) :
    loss w = ∑ i, (w i)^2 * (Real.log (1+|w i|)*(2+Real.log (1+|w i|))) / b |w i| ^ 2 := by
  rw [loss,sq,sq,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := b_pos (abs_nonneg (w i))
  rw [D,d]
  field_simp
  unfold b
  ring

theorem loss_nn (w : Vec) : 0 ≤ loss w := by
  rw [stable_loss]
  apply Finset.sum_nonneg
  intro i _
  have h := Real.log_nonneg (show 1 ≤ 1+|w i| by simp)
  positivity

def impulsePart (v a : Vec) := sq a / (norm (v+a) + norm v)
def alignmentPart (v a : Vec) := alignment v a / (norm (v+a) + norm v)
def reduction (w : Vec) := loss w / (norm w + norm (D w))

private theorem diff (x y : Vec) :
    norm x - norm y = (sq x - sq y)/(norm x+norm y) := by
  by_cases hz : norm x + norm y = 0
  · rw [hz,div_zero]
    linarith [norm_nn x,norm_nn y]
  · rw [eq_div_iff hz,← norm_sq,← norm_sq]
    ring

theorem speed_balance (v a : Vec) :
    norm (D (v+a)) - norm v =
      impulsePart v a + alignmentPart v a - reduction (v+a) := by
  rw [impulsePart,alignmentPart,← add_div,reduction,loss,← diff]
  have h := diff (v+a) v
  rw [square_change,show sq v + sq a + alignment v a - sq v = sq a + alignment v a by ring] at h
  linarith

def mean {m : ℕ} (x : Fin m → ℝ) := (∑ i, x i) / (m:ℝ)
def variance {m : ℕ} (x : Fin m → ℝ) := mean (fun i => (x i)^2) - (mean x)^2
def covariance {m : ℕ} (x y : Fin m → ℝ) := mean (fun i => x i*y i) - mean x*mean y

theorem eight_centres (v a : Fin 8 → Vec) :
    mean (fun i => norm (D (v i+a i))) - mean (fun i => norm (v i)) =
    mean (fun i => impulsePart (v i) (a i)) + mean (fun i => alignmentPart (v i) (a i)) -
      mean (fun i => reduction (v i+a i)) := by
  unfold mean
  rw [← sub_div,← Finset.sum_sub_distrib,← add_div,← sub_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact congrArg (fun z : ℝ => z / ((8:ℕ):ℝ)) (Finset.sum_congr rfl fun i _ => speed_balance _ _)

theorem variance_identity {m : ℕ} (u r : Fin m → ℝ) :
    variance (u-r) = variance u + variance r - 2*covariance u r := by
  have h (i : Fin m) : (u i-r i)^2 = (u i)^2+(r i)^2-2*(u i*r i) := by ring
  simp only [variance,covariance,mean,h,Pi.sub_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

end TriOctagon.Speed
