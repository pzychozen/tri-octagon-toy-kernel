module

public import TriOctagon.Native
public import Mathlib.Tactic.FinCases

/-! Paper A Theorem 1(i,ii) and Proposition 2, with both incidences counted. -/
@[expose] public section
noncomputable section

namespace TriOctagon.Cover
open Native
variable {d n : ℕ} [NeZero n]

/-- Canonical representatives make sense even when d does not divide n. -/
def pull (n : ℕ) {d : ℕ} {α : Type} (x : ZMod d → α) : ZMod n → α :=
  fun i => x (i.val : ZMod d)

theorem pull_eq {α : Type} (h : d ∣ n) (x : ZMod d → α) :
    pull n x = x ∘ ZMod.castHom h (ZMod d) := by
  funext i
  simp only [pull, Function.comp_apply, ZMod.castHom_apply, ZMod.cast_eq_val]

theorem pull_inj (h : d ∣ n) : Function.Injective (pull n (d:=d) (α:=ℂ)) := by
  intro x y e
  rw [pull_eq h, pull_eq h] at e
  funext i
  obtain ⟨j,hj⟩ := ZMod.castHom_surjective h i
  simpa only [Function.comp_apply, hj] using congrFun e j

theorem lap_cover (h : d ∣ n) (x : State d) :
    lap (pull n x) = pull n (lap x) := by
  rw [pull_eq h, pull_eq h]
  funext i
  simp only [lap, Function.comp_apply, map_sub, map_add, map_one]

theorem pre_cover (h : d ∣ n) (eps g : ℝ) (k : Wells d) (x : State d) :
    pre eps g (pull n k) (pull n x) = pull n (pre eps g k x) := by
  funext i
  simp only [pre, lap_cover h, pull]

theorem sync_cover (h : d ∣ n) (l : ℝ) (v : State d) :
    sync l (pull n v) = pull n (sync l v) := by
  rw [pull_eq h, pull_eq h]
  funext i
  simp only [sync, kick, Function.comp_apply, map_sub, map_add, map_one]

theorem step_cover (h : d ∣ n) (eps g l : ℝ) (k : Wells d) (x : State d) :
    step eps g l (pull n k) (pull n x) = pull n (step eps g l k x) := by
  rw [step, pre_cover h, sync_cover h]
  rfl

/-- Every sampled time, with zero entries permitted. -/
theorem iterate_cover (h : d ∣ n) (eps g l : ℝ) (k : Wells d) (x : State d) (t : ℕ) :
    (step eps g l (pull n k))^[t] (pull n x) = pull n ((step eps g l k)^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_cover h]

theorem twelve (eps g l : ℝ) (k : Wells 3) (x : State 3) (t : ℕ) :
    (step eps g l (pull 12 k))^[t] (pull 12 x) =
      pull 12 ((step eps g l k)^[t] x) :=
  iterate_cover (by decide : 3 ∣ 12) eps g l k x t

omit [NeZero n] in
private theorem prev_cast (hn : 0 < n) : ((n-1 : ℕ) : ZMod n) = -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← Nat.cast_one (R:=ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hn, ZMod.natCast_self]

omit [NeZero n] in
private theorem pull_at (x : State d) (j : ℕ) (hj : j < n) :
    pull n x (j : ZMod n) = x (j : ZMod d) := by
  rw [pull, ZMod.val_natCast, Nat.mod_eq_of_lt hj]

omit [NeZero n] in
private theorem lap_at_zero (hn : 1 < n) (x : State d) :
    lap (pull n x) 0 = x ((n-1 : ℕ) : ZMod d) + x 1 - 2 * x 0 := by
  have hm := pull_at x (n-1) (by omega : n-1 < n)
  rw [prev_cast (by omega : 0 < n)] at hm
  have hp := pull_at x 1 hn
  simp only [Nat.cast_one] at hp
  rw [lap, zero_sub, zero_add, hm, hp]
  simp [pull]

private theorem separate {a b : ZMod d} (h : ∀ x : State d, x a = x b) : a = b := by
  by_contra hn
  have he := h (fun i => if i = b then 1 else 0)
  simp [hn] at he

omit [NeZero n] in
private theorem dvd_of_prev (hn : 0 < n) (h : ((n-1 : ℕ) : ZMod d) = -1) : d ∣ n := by
  apply (ZMod.natCast_eq_zero_iff n d).mp
  calc
    (n : ZMod d) = ((n - 1 : ℕ) : ZMod d) + 1 := by
      rw [← Nat.cast_one (R:=ZMod d), ← Nat.cast_add, Nat.sub_add_cancel hn]
    _ = 0 := by rw [h, neg_add_cancel]

theorem intertwining_iff :
    (∀ x : State d, lap (pull n x) = pull n (lap x)) ↔ d ∣ n := by
  refine ⟨fun h => ?_, fun h => lap_cover h⟩
  have hn : 0 < n := NeZero.pos _
  by_cases h1 : n = 1
  · subst n
    by_contra hd
    have hn1 : (1 : ZMod d) ≠ 0 := by
      simpa using (mt (ZMod.natCast_eq_zero_iff 1 d).mp hd)
    have e := congrFun (h (fun i => if i = 0 then 1 else 0)) 0
    have ho : (1 : ZMod 1) = 0 := by decide
    simp [lap, ho, pull, hn1] at e
  · apply dvd_of_prev hn
    apply separate
    intro x
    have e := congrFun (h x) 0
    rw [lap_at_zero (by omega)] at e
    simpa [pull, lap] using e

def Invariant (n d : ℕ) : Prop :=
  ∀ x : State d, ∃ y : State d, lap (pull n x) = pull n y

/-- The repeated endpoints of the 3-cycle see a single distinct neighbor.
On a 2-cycle the same neighbor is counted twice. -/
theorem exception : Invariant 3 2 ∧ ¬ (∀ x : State 2, lap (pull 3 x) = pull 3 (lap x)) := by
  refine ⟨?_, by rw [intertwining_iff]; decide⟩
  intro x
  refine ⟨(fun j => if j = 0 then x 1 - x 0 else 2 * (x 0 - x 1)), ?_⟩
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · change x 0 + x 1 - 2 * x 0 = x 1 - x 0
    ring
  · change x 0 + x 0 - 2 * x 1 = 2 * (x 0 - x 1)
    ring
  · change x 1 + x 0 - 2 * x 0 = x 1 - x 0
    ring

variable [NeZero d]

theorem invariant_iff (hlen : d ≤ n) :
    Invariant n d ↔ d ∣ n ∨ (n = 3 ∧ d = 2) := by
  constructor
  · intro h
    have hd : 0 < d := NeZero.pos _
    by_cases eq : d = n
    · exact Or.inl (eq ▸ dvd_refl _)
    have lt : d < n := by omega
    have e : ∀ x : State d, lap (pull n x) 0 = lap (pull n x) (d : ZMod n) := by
      intro x
      obtain ⟨y,hy⟩ := h x
      rw [hy, pull_at y d lt, ZMod.natCast_self]
      simp [pull]
    have key : ∀ x : State d, x ((n-1 : ℕ) : ZMod d) + x 1 =
        x (-1) + pull n x ((d+1 : ℕ) : ZMod n) := by
      intro x
      have hh := e x
      have hm := pull_at x (d-1) (by omega : d-1 < n)
      rw [prev_cast hd] at hm
      have hc : (d:ZMod n) - 1 = ((d-1:ℕ):ZMod n) := by rw [Nat.cast_sub hd, Nat.cast_one]
      rw [lap_at_zero (by omega), lap, hc, hm, pull_at x d lt,
          ZMod.natCast_self] at hh
      simpa only [Nat.cast_add, Nat.cast_one, sub_left_inj] using hh
    by_cases long : d+1 < n
    · left
      apply dvd_of_prev (by omega : 0 < n)
      apply separate
      intro x
      have hh := key x
      rw [pull_at _ _ long, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at hh
      exact add_right_cancel hh
    · have en : d+1 = n := by omega
      have hv : (1 : ZMod d) = -1 := by
        apply separate
        intro x
        have hh := key x
        rw [en, ZMod.natCast_self, show n-1=d by omega, ZMod.natCast_self] at hh
        apply add_left_cancel (a:=x 0)
        simpa [pull, add_comm] using hh
      have dvd : d ∣ 2 := by
        apply (ZMod.natCast_eq_zero_iff 2 d).mp
        rw [Nat.cast_ofNat, ← one_add_one_eq_two, ← eq_neg_iff_add_eq_zero]
        exact hv
      have le := Nat.le_of_dvd (by decide : 0 < 2) dvd
      by_cases one : d = 1
      · exact Or.inl (by rw [one]; exact one_dvd _)
      right
      omega
  · rintro (h | ⟨rfl,rfl⟩)
    · exact fun x => ⟨lap x, lap_cover h x⟩
    · exact exception.1

theorem all_invariant :
    Invariant n d ↔ n < d ∨ d ∣ n ∨ (n = 3 ∧ d = 2) := by
  by_cases h : n < d
  · refine iff_of_true ?_ (Or.inl h)
    intro x
    refine ⟨fun j => lap (pull n x) (j.val : ZMod n), ?_⟩
    funext i
    simp only [pull, ZMod.val_natCast, Nat.mod_eq_of_lt ((ZMod.val_lt i).trans h),
      ZMod.natCast_zmod_val]
  · rw [or_iff_right h, invariant_iff (le_of_not_gt h)]

/-- Linear normalization is by half for a fourfold cover. -/
def half {m : ℕ} (x : State m) : State m := fun i => x i / 2

theorem normalized_energy (x : State 3) :
    let y := half (pull 12 x)
    (∑ i, ‖y i‖^2) = ∑ j, ‖x j‖^2 := by
  intro y
  have e₁ : (Finset.univ : Finset (ZMod 12)) =
      {0,1,2,3,4,5,6,7,8,9,10,11} := by decide
  have e₂ : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have he (j : ZMod 12) : ‖y j‖^2 = ‖x (j.val : ZMod 3)‖^2/4 := by
    simp only [y,half,pull,norm_div,div_pow]
    norm_num
  rw [e₁,e₂]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,he]
  change ‖x 0‖^2/4 + (‖x 1‖^2/4 + (‖x 2‖^2/4 +
    (‖x 0‖^2/4 + (‖x 1‖^2/4 + (‖x 2‖^2/4 +
    (‖x 0‖^2/4 + (‖x 1‖^2/4 + (‖x 2‖^2/4 +
    (‖x 0‖^2/4 + (‖x 1‖^2/4 + ‖x 2‖^2/4)))))))))) = _
  ring

theorem normalized_lap (x : State 3) :
    lap (half (pull 12 x)) = half (pull 12 (lap x)) := by
  rw [← lap_cover (by decide : 3 ∣ 12)]
  funext i
  simp only [lap,half]
  ring

theorem normalized_not_nonlinear :
    let x : State 3 := fun _ => 2
    let k : Wells 3 := fun _ => 4
    step 1 (1/5) 0 (pull 12 k) (half (pull 12 x)) ≠
      half (pull 12 (step 1 (1/5) 0 k x)) := by
  intro x k h
  have he := congrFun h 0
  norm_num [step,sync_off,pre,lap,pull,half,x,k] at he

end TriOctagon.Cover
