module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Coordinatewise fusion of post-local Y with post-drive Q in Volume III. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Fusion

variable {n : ℕ}
abbrev Values (n : ℕ) := Fin n → ℝ
abbrev Graph (n : ℕ) := Fin n → Finset (Fin n)

def w (q : ℝ) := |q| + 1/10^8
def mass (G : Finset (Fin n)) (Q : Values n) := ∑ j ∈ G, w (Q j)
def center (G : Finset (Fin n)) (Q Y : Values n) :=
  (∑ j ∈ G, w (Q j)*Y j) / mass G Q

theorem mass_pos {G : Finset (Fin n)} (h : G.Nonempty) (Q : Values n) :
    0 < mass G Q :=
  Finset.sum_pos (fun _ _ => by unfold w; positivity) h

theorem center_singleton (j : Fin n) (Q Y : Values n) :
    center {j} Q Y = Y j := by
  have hw : 0 < w (Q j) := by unfold w; positivity
  simp only [center,mass,Finset.sum_singleton]
  exact mul_div_cancel_left₀ _ hw.ne'

theorem center_ext {G : Finset (Fin n)} (Q : Values n) {X Y : Values n}
    (h : ∀ i ∈ G, X i = Y i) : center G Q X = center G Q Y := by
  unfold center
  exact congrArg (· / mass G Q) (Finset.sum_congr rfl fun i hi => by rw [h i hi])

theorem center_delta (G : Finset (Fin n)) (Q X Y : Values n) :
    center G Q X - center G Q Y = center G Q (X-Y) := by
  simp only [center,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_div]

def shift (k c y : ℝ) := y + k*(c-y)

def band (G : Finset (Fin n)) (Q Y : Values n) : Values n := fun i =>
  if i ∈ G ∧ 2 ≤ G.card then shift (0.02*Q i) (center G Q Y) (Y i) else Y i

theorem band_skip {G : Finset (Fin n)} (h : G.card ≤ 1) (Q Y : Values n) :
    band G Q Y = Y := by
  funext i
  simp [band,show ¬ 2 ≤ G.card by omega]

/-- Earlier disjoint writes leave the next band's operands unchanged. -/
theorem untouched {G H : Finset (Fin n)} (h : Disjoint G H) (Q Y : Values n) :
    center G Q (band H Q Y) = center G Q Y := by
  apply center_ext
  exact fun i hi => by simp [band,Finset.disjoint_left.mp h hi]

theorem commute {G H : Finset (Fin n)} (h : Disjoint G H) (Q Y : Values n) :
    band G Q (band H Q Y) = band H Q (band G Q Y) := by
  funext i
  have he := untouched h Q Y
  have hf := untouched h.symm Q Y
  by_cases hi : i ∈ G
  · have hj := Finset.disjoint_left.mp h hi
    simp only [band] at he hf ⊢
    simp [he,hj]
  · simp only [band] at he hf ⊢
    simp [hf,hi]

theorem band_delta {G : Finset (Fin n)} {i j : Fin n} (hi : i ∈ G) (hj : j ∈ G)
    (hd : i ≠ j) (Q X Y : Values n) (h : ∀ k ∈ G, k ≠ j → X k = Y k) :
    band G Q X i - band G Q Y i =
      (0.02 * Q i) * (w (Q j)*(X j-Y j) / mass G Q) := by
  have hn : 2 ≤ G.card := Finset.one_lt_card.mpr ⟨i,hi,j,hj,hd⟩
  have he : center G Q X - center G Q Y = w (Q j)*(X j-Y j) / mass G Q := by
    rw [center_delta,center,Finset.sum_eq_single_of_mem j hj]
    · rfl
    · intro k hk hkj
      simp [h k hk hkj]
  rw [← he]
  simp only [band,ite_eq_left (And.intro hi hn),shift,h i hi hd]
  ring

theorem bridge {G : Finset (Fin n)} {i j : Fin n} (hi : i ∈ G) (hj : j ∈ G)
    (hd : i ≠ j) (Q X Y : Values n) (h : ∀ k ∈ G, k ≠ j → X k = Y k)
    (hq : Q i ≠ 0) (hj' : X j ≠ Y j) : band G Q X i ≠ band G Q Y i := by
  apply sub_ne_zero.mp
  rw [band_delta hi hj hd Q X Y h]
  have hw : 0 < w (Q j) := by unfold w; positivity
  exact mul_ne_zero (mul_ne_zero (by norm_num) hq)
    (div_ne_zero (mul_ne_zero hw.ne' (sub_ne_zero.mpr hj')) (mass_pos ⟨i,hi⟩ Q).ne')

/-- The finite-horizon Universe pass. Only the row currently visited changes. -/
def row (N : Graph n) (Q Y : Values n) (i : Fin n) :=
  if (N i).Nonempty then shift (0.03*Q i) (center (N i) Q Y) (Y i) else Y i

def sweep (N : Graph n) (Q Y : Values n) : ℕ → Values n
  | 0 => Y
  | k+1 => fun i =>
    if i.val = k then row N Q (sweep N Q Y k) i else sweep N Q Y k i

def ordered (N : Graph n) (Q Y : Values n) := sweep N Q Y n

theorem prior (N : Graph n) (Q Y : Values n) (i : Fin n) {k : ℕ} (h : k ≤ i.val) :
    sweep N Q Y k i = Y i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sweep,ite_eq_right (show i.val ≠ k by omega)]
    exact ih (by omega)

theorem after (N : Graph n) (Q Y : Values n) (i : Fin n) {k : ℕ} (h : i.val < k) :
    sweep N Q Y k i = row N Q (sweep N Q Y i.val) i := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [sweep]
    split
    next he => rw [he]
    next => exact ih (by omega)

/-- All positions read while computing row i, including its own. -/
theorem frontier (N : Graph n) (Q Y : Values n) (i j : Fin n) :
    sweep N Q Y i.val j = if j < i then ordered N Q Y j else Y j := by
  split
  next h => rw [ordered,after N Q Y j h,after N Q Y j j.isLt]
  next h => exact prior N Q Y j (le_of_not_gt h)

theorem ordered_write (N : Graph n) (Q Y : Values n) (i : Fin n) :
    ordered N Q Y i =
    if (N i).Nonempty then
      shift (0.03*Q i) (center (N i) Q (fun j => if j < i then ordered N Q Y j else Y j)) (Y i)
    else Y i := by
  conv_lhs => rw [ordered,after N Q Y i i.isLt,row,prior N Q Y i le_rfl]
  exact congrArg (fun X => if (N i).Nonempty then
      shift (0.03*Q i) (center (N i) Q X) (Y i) else Y i)
    (funext (frontier N Q Y i))

/-- The exact correction to a frozen simultaneous read comes only from earlier writes. -/
theorem correction (N : Graph n) (Q Y : Values n) (i : Fin n) :
    ordered N Q Y i - row N Q Y i =
    (0.03*Q i) * center (N i) Q (fun j => if j < i then ordered N Q Y j - Y j else 0) := by
  rw [ordered_write,row]
  split
  next =>
    let X := fun j => if j < i then ordered N Q Y j else Y j
    have he : (fun j => if j < i then ordered N Q Y j - Y j else 0) = X-Y := by
      funext j
      simp only [X,Pi.sub_apply]
      split <;> simp
    rw [he,← center_delta]
    unfold shift X
    ring
  next h =>
    have h0 := Finset.not_nonempty_iff_eq_empty.mp h
    simp [center,h0]

/-- A two-row reciprocal selection exposes the indirect return coefficient. -/
theorem reciprocal (N : Graph n) (Q Y : Values n) (i j : Fin n) (h : i < j)
    (hi : N i = {j}) (hj : N j = {i}) :
    ordered N Q Y j - row N Q Y j = 0.03*Q j * (0.03*Q i) * (Y j-Y i) := by
  simp only [correction,hj,center_singleton,ite_eq_left h]
  rw [ordered_write N Q Y i,hi]
  simp only [Finset.singleton_nonempty,ite_true,center_singleton,ite_eq_right (not_lt.mpr h.le),shift]
  ring

/-- With the graph and Q fixed, a selection-closed component does not read outside Y. -/
theorem locality {N : Graph n} (Q X Y : Values n) (G : Finset (Fin n))
    (closed : ∀ i ∈ G, N i ⊆ G) (agree : ∀ i ∈ G, X i = Y i) :
    ∀ i ∈ G, ordered N Q X i = ordered N Q Y i := by
  suffices h : ∀ k, ∀ i ∈ G, sweep N Q X k i = sweep N Q Y k i from h n
  intro k
  induction k with
  | zero => exact agree
  | succ k ih =>
    intro i hi
    have same := center_ext (G := N i) Q (X := sweep N Q X k) (Y := sweep N Q Y k)
      (fun j hj => ih j (closed i hi hj))
    simp only [sweep,row,same,ih i hi]

theorem return_visible (N : Graph n) (Q Y : Values n) (i j : Fin n) (h : i < j)
    (hi : N i = {j}) (hj : N j = {i}) (hqi : Q i ≠ 0) (hqj : Q j ≠ 0)
    (hy : Y j ≠ Y i) : ordered N Q Y j ≠ row N Q Y j := by
  apply sub_ne_zero.mp
  rw [reciprocal N Q Y i j h hi hj]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hqj)
    (mul_ne_zero (by norm_num) hqi)) (sub_ne_zero.mpr hy)

end TriOctagon.Fusion
