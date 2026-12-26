module

public import TriOctagon.ContactSelection

/-!
The informative-comparison clock of NGI 16. Neutral observations freeze this
clock. These exact-real results omit the implementation's roundoff tolerances.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.PredictiveDoubt

def update (x y : ℝ) : ℝ := (7*x+y)/8

def surprise (x y : ℝ) : Prop := (y = 1 ∨ y = -1) ∧ x*y < -1/5

def pause (x : ℝ) (count : ℕ) : Prop := |x| ≤ 8/25 ∨ 2 ≤ count

theorem preserved {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |update x y| ≤ 1 := by
  rw [abs_le] at hx hy ⊢
  unfold update
  constructor <;> linarith

theorem exact_drop {x y : ℝ} (h : surprise x y) :
    1 + |update x y| = (1 + |x|) * (7/8) := by
  obtain ⟨hb, hl⟩ := h
  unfold update
  rcases hb with rfl | rfl
  · rw [abs_of_neg (show (7*x+1)/8 < 0 by linarith), abs_of_neg (show x < 0 by linarith)]
    ring
  · rw [abs_of_pos (show (7*x+ -1)/8 > 0 by linarith), abs_of_pos (show x > 0 by linarith)]
    ring

theorem consecutive (x y : ℕ → ℝ) (n : ℕ)
    (step : ∀ j < n, x (j+1) = update (x j) (y j))
    (bad : ∀ j < n, surprise (x j) (y j)) :
    1 + |x n| = (1 + |x 0|) * (7/8)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step n (by omega), exact_drop (bad n (by omega)),
        ih (fun j hj => step j (by omega)) (fun j hj => bad j (by omega)),pow_succ,mul_assoc]

theorem fourth (x y : ℕ → ℝ) (start : |x 0| ≤ 1)
    (step : ∀ j < 4, x (j+1) = update (x j) (y j))
    (bad : ∀ j < 4, surprise (x j) (y j)) :
    |x 4| ≤ 353/2048 := by
  have h := consecutive x y 4 step bad
  linarith

/-- Wrapping the counter at four cannot cause a premature resumption. -/
theorem pause_at_wrap (x y : ℕ → ℝ) (start : |x 0| ≤ 1)
    (step : ∀ j < 4, x (j+1) = update (x j) (y j))
    (bad : ∀ j < 4, surprise (x j) (y j)) : pause (x 4) (4 % 4) := by
  exact Or.inl (by linarith [fourth x y start step bad])

theorem no_fifth (x y : ℕ → ℝ) (start : |x 0| ≤ 1)
    (step : ∀ j < 4, x (j+1) = update (x j) (y j))
    (bad : ∀ j < 4, surprise (x j) (y j)) : ¬ surprise (x 4) (y 4) := by
  have h := abs_le.mp (fourth x y start step bad)
  rintro ⟨he,hl⟩
  rcases he with e | e <;> rw [e] at hl <;> linarith

theorem sharp : surprise 1 (-1) ∧ surprise (3/4) (-1) ∧
    surprise (17/32) (-1) ∧ surprise (87/256) (-1) ∧
    update 1 (-1) = 3/4 ∧ update (3/4) (-1) = 17/32 ∧
    update (17/32) (-1) = 87/256 ∧ update (87/256) (-1) = 353/2048 := by
  norm_num [surprise, update]

/-- Include shared random draws in the tape. If two histories have exactly
    the same local observations, a deterministic reader cannot satisfy two
    different required first actions. -/
theorem identical_history {S O A : Type} (step : S → O → S) (choose : S → A)
    (s : S) {as bs : List O} (same : as = bs) {a b : A} (different : a ≠ b) :
    ¬ (choose (as.foldl step s) = a ∧ choose (bs.foldl step s) = b) := by
  rintro ⟨ha,hb⟩
  rw [same] at ha
  exact different (ha.symm.trans hb)

end TriOctagon.PredictiveDoubt
