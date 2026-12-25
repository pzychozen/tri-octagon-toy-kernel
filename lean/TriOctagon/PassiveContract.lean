module

public import TriOctagon.AxialLedger
public import TriOctagon.Historical

/-! Exact mathematical core of the historical comparison and AX02.
The supplied sample's index is checked before evaluating a residual. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PassiveContract
open Native AxialLedger

abbrev Sample := ℕ × Tri

def forecast (ε g l : ℝ) (k : Wells 3) (x : Tri) := A x + change ε g l k x

inductive Report where
  | prediction (m : Mat)
  | supplied (m residual : Mat)
  | reject

def query (ε g l : ℝ) (k : Wells 3) (p : Sample) (after : Option Sample) : Report :=
  let m := forecast ε g l k p.2
  match after with
  | none => .prediction m
  | some (j,z) => if j = p.1 + 1 then .supplied m (A z - m) else .reject

theorem exact_forecast (ε g l : ℝ) (k : Wells 3) (x : Tri) :
    forecast ε g l k x = A (step ε g l k x) := by
  rw [forecast,← seven,add_sub_cancel]

theorem prediction_only (ε g l : ℝ) (k : Wells 3) (p : Sample) :
    query ε g l k p none = .prediction (A (step ε g l k p.2)) := by
  simp [query,exact_forecast]

theorem rejected_iff (ε g l : ℝ) (k : Wells 3) (p z : Sample) :
    query ε g l k p (some z) = .reject ↔ z.1 ≠ p.1+1 := by
  simp [query]

theorem supplied (ε g l : ℝ) (k : Wells 3) (p : Sample) (z : Tri) :
    query ε g l k p (some (p.1+1,z)) =
      .supplied (A (step ε g l k p.2)) (A z - A (step ε g l k p.2)) := by
  simp [query,exact_forecast]

theorem comparison_zero (ε g l : ℝ) (k : Wells 3) (p : Sample) :
    query ε g l k p (some (p.1+1,step ε g l k p.2)) =
      .supplied (A (step ε g l k p.2)) 0 := by rw [supplied,sub_self]

/-- Even when the actual next sample is nonzero there is a different
index-adjacent sample with exactly the same predicted and actual areas. -/
theorem false_parent (ε g l : ℝ) (k : Wells 3) (p : Sample)
    (hne : step ε g l k p.2 ≠ 0) :
    ∃ z, z ≠ step ε g l k p.2 ∧
      query ε g l k p (some (p.1+1,z)) =
      query ε g l k p (some (p.1+1,step ε g l k p.2)) := by
  let w := step ε g l k p.2
  have hm : A (-w) = A w := by
    funext i j
    simp [A,Readouts.area]
  refine ⟨-w,?_,?_⟩
  · intro e
    have eq : (2:ℂ) • w = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact e
    exact hne ((smul_eq_zero.mp eq).resolve_left (by norm_num))
  · rw [supplied,supplied,hm]

variable {O : Type}

/-- Observer receives both samples. Its state can change arbitrarily after
the update but is absent from the native function's arguments. -/
def observe (F : Tri → Tri) (r : O → Tri → Tri → O) (p : Tri × O) : Tri × O :=
  (F p.1, r p.2 p.1 (F p.1))

theorem erase (F : Tri → Tri) (r : O → Tri → Tri → O) (p : Tri × O) (n : ℕ) :
    ((observe F r)^[n] p).1 = F^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg F ih

theorem matched_runs {P : Type} (a : Historical.Profile)
    (r : O → Tri → Tri → O) (s : P → Tri → Tri → P)
    (x y : Tri) (u : O) (v : P) :
    (∀ n : ℕ,
      ((observe (Historical.polar (Historical.wells a)) r)^[n] (x,u)).1 =
      ((observe (step (1/20) (1/5) (1/1000) (Historical.wells a)) s)^[n] (y,v)).1)
      ↔ x = y := by
  constructor
  · exact fun h => h 0
  · rintro rfl n
    rw [erase,erase]
    exact (Historical.trajectories n a x).1

/-- At the homogeneous real probe the output magnitudes alone recover
every well whenever each well is above -19. -/
theorem probe (k : Wells 3) (hk : ∀ i, -19 < k i) (g l : ℝ) (i : Site) :
    20 * ‖step (1/20) g l k (fun _ => 1) i‖ - 19 = k i := by
  rw [norm_step]
  have h : pre (1/20) g k (fun _ => 1) i = ((19+k i : ℝ)/20 : ℝ) := by
    simp [pre,Native.lap]
    ring
  rw [h,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hk i])]
  ring

theorem identifiable {k b : Wells 3} (hk : ∀ i, -19 < k i) (hb : ∀ i, -19 < b i)
    (g l g' l' : ℝ) (matchProbe :
      ∀ i, ‖step (1/20) g l k (fun _ => 1) i‖ =
        ‖step (1/20) g' l' b (fun _ => 1) i‖) : k = b := by
  funext i
  have h := probe k hk g l i
  rw [matchProbe,probe b hb] at h
  exact h.symm

end TriOctagon.PassiveContract
