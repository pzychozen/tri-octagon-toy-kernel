module

public import TriOctagon.ComparisonTuning
public import TriOctagon.ComparisonDistance

/-! HISTORY §7. The isolated-channel example under nonnegative tuning. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Comparison
open Historical Native HistoryChart

def seed : Tri := fun j => if j = 0 then 1 else 0
def first : Levels := fun j => if j = 0 then 3/5 else 1/5
def second (k : Wells 3) : Levels := fun j => if j = 0 then 287/625 else 699/2500 + k j / 100

theorem stays_real {k : Wells 3} {x : Tri} {r : Levels}
    (h : pre (1/20) (1/5) k x = lift r) (hr : ∀ i, 0 ≤ r i) :
    polar k x = lift r := by
  rw [matched,step,h]
  have ha (j) : (lift r j).arg = 0 := Complex.arg_ofReal_of_nonneg (hr j)
  funext i
  simp [sync,turn,kick,pair,ha]

theorem first_update (k : Wells 3) (h : k 0 = 1) :
    polar k seed = lift first := by
  apply stays_real
  · funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;>
      simp only [pre,lap,show (2:Site)+1 = 0 by decide] <;>
      norm_num [seed,first,lift,h,show (0:Site)-1 ≠ 0 by decide,
        show (2:Site) ≠ 0 by decide,show (1:Site)+1 ≠ 0 by decide,
        show (2:Site)-1 ≠ 0 by decide]
  · intro i
    unfold first
    split <;> norm_num

theorem second_update (k : Wells 3) (h : k 0 = 1) (hk : ∀ i, 0 ≤ k i) :
    polar k (lift first) = lift (second k) := by
  apply stays_real
  · funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl|rfl|rfl <;>
      simp only [pre,lap,show (2:Site)+1 = 0 by decide] <;>
      norm_num [first,second,lift,h,Complex.norm_real,Real.norm_eq_abs,
        show (0:Site)-1 ≠ 0 by decide,show (2:Site) ≠ 0 by decide,
        show (1:Site)+1 ≠ 0 by decide,show (2:Site)-1 ≠ 0 by decide] <;> ring
  · intro i
    have := hk i
    unfold second
    split <;> positivity

/-- The first states agree exactly. The second states expose the
entire norm of the well difference even after optimal alignment. -/
theorem delayed (k : Wells 3) (h : k 0 = 1) (hk : ∀ i, 0 ≤ k i) :
    polar k seed = polar l01 seed ∧
    aligned ((polar k)^[2] seed) ((polar l01)^[2] seed) ^ 2 =
      ((k 1-1)^2+(k 2-1)^2)/10000 := by
  refine ⟨(first_update k h).trans (first_update l01 rfl).symm,?_⟩
  change aligned (polar k (polar k seed)) (polar l01 (polar l01 seed)) ^ 2 = _
  rw [first_update k h,first_update l01 rfl,second_update k h hk,
    second_update l01 rfl (fun _ => zero_le_one)]
  apply le_antisymm
  · rw [aligned,Real.sq_sqrt (best_nonneg _ _)]
    apply (best_le _ _ norm_one).trans
    simp only [cost,lift,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num [second,l01,show (2:Site) ≠ 0 by decide]
    exact le_of_eq (by ring)
  · apply le_trans _ (amplitude_floor _ _)
    have hk₁ := hk 1
    have hk₂ := hk 2
    simp only [lift,Complex.norm_real,Real.norm_eq_abs]
    norm_num [second,l01,show (2:Site) ≠ 0 by decide,abs_of_nonneg (by positivity : 0 ≤ 699/2500+k 1/100),
      abs_of_nonneg (by positivity : 0 ≤ 699/2500+k 2/100)]
    exact le_of_eq (by ring)

/-- A third turn of just the occupied site is visible to its initially
empty neighbour, regardless of the well values. -/
theorem third_turn (ε g : ℝ) (hg : g ≠ 0) (k : Wells 3) :
    pre ε g k (Symmetry.rotate (rotor (2*Real.pi/3)) seed) 1 ≠ pre ε g k seed 1 := by
  have hn : rotor (2*Real.pi/3) ≠ 1 := by
    intro h
    have he := congrArg Complex.re h
    rw [rotor,Complex.exp_ofReal_mul_I_re,Complex.one_re] at he
    obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp he
    have heq : (3:ℝ)*n = 1 := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    have : 3*n = (1:ℤ) := by exact_mod_cast heq
    omega
  simp [pre,lap,Symmetry.rotate,seed,show (1:Site)+1 ≠ 0 by decide,hg,hn]

end TriOctagon.Comparison
