module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Kinetic accounting for Volume I and coordinate seam counterexamples. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Motion

abbrev Vector := Fin 3 → ℝ
abbrev System := Fin 8 → Vector
def sq (x : Vector) := ∑ k, (x k)^2
def dot (x y : Vector) := ∑ k, x k*y k
def rpco (u : Vector) : Vector := fun k => u k / (1 + Real.log (1+|u k|))
def loss (u : Vector) := (sq u - sq (rpco u))/2
def kinetic (v : System) := (∑ i, sq (v i))/2
def update (v a : System) : System := fun i => rpco (v i + a i)

theorem loss_nonneg (u : Vector) : 0 ≤ loss u := by
  unfold loss
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  apply Finset.sum_le_sum
  intro k _
  have hl := Real.log_nonneg (show 1 ≤ 1 + |u k| by linarith [abs_nonneg (u k)])
  rw [rpco,div_pow]
  exact div_le_self (sq_nonneg _) (by nlinarith)

private theorem body (v a : Vector) :
    sq (rpco (v+a)) = sq v + 2*dot v a + sq a - 2*loss (v+a) := by
  have he : sq (v+a) = sq v + 2*dot v a + sq a := by
    unfold sq dot
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
  unfold loss
  linarith

/-- a i is the actual kick at body i, including any earlier positional writes. -/
theorem balance (v a : System) :
    kinetic (update v a) - kinetic v =
      (∑ i, dot (v i) (a i)) + (∑ i, sq (a i))/2 - ∑ i, loss (v i + a i) := by
  unfold kinetic
  simp only [update,body,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

def kick (gain drive : ℝ) (mode : Fin 8 → Bool) (d : System) : System :=
  fun i k => 0.1 * gain * drive * (if mode i then -1 else 1) *
    d i k / (Real.sqrt (sq (d i)) + 0.01)

theorem post_toggle (v d : System) (gain drive : ℝ) (mode : Fin 8 → Bool) :
    let a := kick gain drive mode d
    kinetic (update v a) - kinetic v ≤ (∑ i, dot (v i) (a i)) + (∑ i, sq (a i))/2 := by
  dsimp only
  rw [balance]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ => loss_nonneg _)

def wrap (x : ℝ) := x - 10 * ⌊x/10⌋
def detectorSq (x y : Vector) := sq (fun k => wrap (y k - x k))

theorem seam (x d : ℝ) : wrap (x+d) - x = d - 10 * ⌊(x+d)/10⌋ := by unfold wrap; ring

/-- On a single moving coordinate, a negative displacement of any size
strictly between zero and one yields a reading greater than nine. -/
theorem negative_reading {d : ℝ} (hd : 0 < d) (hu : d < 1) :
    wrap (-d) = 10-d ∧ 9 < wrap (-d) := by
  have hf : ⌊-d/10⌋ = (-1:ℤ) := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  rw [wrap,hf]
  push_cast
  constructor <;> linarith

theorem false_alarm :
    let x : Vector := ![5,0,0]
    let y : Vector := ![4.99,0,0]
    wrap (x 0 - 0.01) = y 0 ∧ sq (y-x) = 0.0001 ∧ detectorSq x y = 99.8001 := by
  norm_num [sq,detectorSq,wrap,Fin.sum_univ_succ]

theorem missed_seam :
    let x : Vector := ![9.99,0,0]
    let y : Vector := ![0.01,0,0]
    wrap (x 0 + 0.02) = y 0 ∧ sq (y-x) = 99.6004 ∧ detectorSq x y = 0.0004 := by
  norm_num [sq,detectorSq,wrap,Fin.sum_univ_succ]

/-- The callback argument can restart without resetting the carried state. -/
def callbacks {α : Type*} (step : ℕ → α → α) (labels : List ℕ) (x : α) :=
  labels.foldl (fun y k => step k y) x

theorem repeated_zero {α : Type*} (step : ℕ → α → α) (x : α) :
    callbacks step [199,0,0] x = step 0 (step 0 (step 199 x)) := rfl

end TriOctagon.Motion
