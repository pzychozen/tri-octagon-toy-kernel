module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Equal heights and finite boundary experiments

The first part treats arbitrary total deterministic actions with an initial
reading and a reading after every action. The second part is a proposed
two-stage return model, with nonnegative real inputs and a zero initial
signal. A final example shows that a threshold action can delay
separation for arbitrarily long.
-/

@[expose] public section
noncomputable section

namespace TriOctagon.SRGObservation

section Experiments

variable {S T U O H E : Type*}

/-- Apply a finite list of actions in the order written. -/
def run (f : U → S → S) : List U → S → S
  | [], s => s
  | u :: w, s => run f w (f u s)

/-- All finite words include the empty word and every intermediate prefix. -/
def Agree (f : U → S → S) (p : S → O) (g : U → T → T) (q : T → O)
    (s : S) (t : T) : Prop :=
  ∀ w, p (run f w s) = q (run g w t)

variable {f : U → S → S} {g : U → T → T} {p : S → O} {q : T → O} {s : S} {t : T}

theorem run_append (f : U → S → S) (w v : List U) (s : S) :
    run f (w ++ v) s = run f v (run f w s) := by
  induction w generalizing s with
  | nil => rfl
  | cons u w ih => exact ih (f u s)

theorem Agree.now (h : Agree f p g q s t) : p s = q t := h []

theorem Agree.after (h : Agree f p g q s t) (u : U) : Agree f p g q (f u s) (g u t) :=
  fun w => h (u :: w)

/-- A test for just the selected starts. A relation need only contain their
synchronized futures. It need not compare every state at the same height. -/
theorem agree_iff_relation :
    Agree f p g q s t ↔
      ∃ R : S → T → Prop, R s t ∧
        (∀ x y, R x y → p x = q y) ∧ (∀ u x y, R x y → R (f u x) (g u y)) := by
  constructor
  · exact fun h => ⟨Agree f p g q, h, fun _ _ hxy => hxy.now,
      fun u _ _ hxy => hxy.after u⟩
  · rintro ⟨R, h, seen, closed⟩ w
    induction w generalizing s t with
    | nil => exact seen s t h
    | cons u w ih => exact ih (closed u s t h)

/-- With height itself readable, global agreement is equivalent to equality
of all extra readings and preservation of height classes by each action. -/
theorem all_heights_iff (step : U → S → S) (height : S → H) (extra : S → E) :
    let obs := fun x => (height x, extra x)
    (∀ x y, height x = height y → Agree step obs step obs x y) ↔
      (∀ x y, height x = height y → extra x = extra y) ∧
      (∀ u x y, height x = height y → height (step u x) = height (step u y)) := by
  dsimp only
  constructor
  · intro h
    exact ⟨fun x y e => congrArg Prod.snd (h x y e).now,
      fun u x y e => congrArg Prod.fst ((h x y e).after u).now⟩
  · rintro ⟨seen, closed⟩ x y e
    exact agree_iff_relation.mpr ⟨fun a b => height a = height b, e,
      fun a b hab => Prod.ext hab (seen a b hab), closed⟩

/-- A policy sees the full reading history, newest first. It can stop early.
The returned transcript is in chronological order. -/
def transcript (step : U → S → S) (obs : S → O) (policy : List O → Option U) :
    ℕ → List O → S → List O
  | 0, _, x => [obs x]
  | n + 1, past, x =>
    let history := obs x :: past
    obs x :: match policy history with
      | none => []
      | some u => transcript step obs policy n history (step u x)

/-- No finite adaptive choice of actions or stopping time can refine agreement. -/
theorem Agree.adaptive (h : Agree f p g q s t) (policy : List O → Option U)
    (n : ℕ) (past : List O) :
    transcript f p policy n past s = transcript g q policy n past t := by
  induction n generalizing s t past with
  | zero => simp only [transcript, h.now]
  | succ n ih =>
    simp only [transcript, h.now]
    cases policy (q t :: past) with
    | none => rfl
    | some u => exact congrArg (List.cons (q t)) (ih (h.after u) (q t :: past))

/-- A policy ignoring values can play any chosen finite action word. -/
def replay (w : List U) (history : List O) : Option U :=
  w[history.length - 1]?

theorem replay_reading (w : List U) (s : S) (prior : List U) (past : List O)
    (len : prior.length = past.length) :
    (transcript f p (replay (prior ++ w)) w.length past s)[w.length]? =
      some (p (run f w s)) := by
  induction w generalizing prior past s with
  | nil => simp [transcript, run]
  | cons u w ih =>
    have choose : replay (prior ++ u :: w) (p s :: past) = some u := by
      simp only [replay, List.length_cons, Nat.add_sub_cancel, ← len]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    simp only [List.length_cons, transcript, choose, List.getElem?_cons_succ, run]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (f u s) (prior ++ [u]) (p s :: past) (by simp [len])

theorem agree_iff_adaptive :
    Agree f p g q s t ↔
      ∀ (policy : List O → Option U) (n : ℕ),
        transcript f p policy n [] s = transcript g q policy n [] t := by
  constructor
  · exact fun h policy n => h.adaptive policy n []
  · intro h w
    apply Option.some.inj
    rw [← replay_reading (f := f) (p := p) w s [] [] rfl,
      ← replay_reading (f := g) (p := q) w t [] [] rfl, h]

end Experiments

section ReturnPath

open Filter Topology
open scoped NNReal

/-- The input enters the exposed coordinate. The internal coordinate has
a common response law, and both coordinates update simultaneously. -/
def port (a b : ℝ≥0) (φ : ℝ≥0 → ℝ≥0) (u : ℝ≥0) (s : ℝ≥0 × ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  (u + b * s.2, a * s.1 + φ s.2)

def outside (a b : ℝ≥0) (φ : ℝ≥0 → ℝ≥0) (w : List ℝ≥0) : ℝ≥0 :=
  (run (port a b φ) w (0, 0)).1

variable {a b r c : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}

/-- A pulse first reads the product and then probes the internal response. -/
theorem pulse (h0 : φ 0 = 0) (a b v : ℝ≥0) :
    outside a b φ [v, 0, 0] = a * b * v ∧
    outside a b φ [v, 0, 0, 0] = b * φ (a * v) := by
  simp [outside, run, port, h0]
  ring

/-- An exact characterization for two reciprocal rescalings of one product.
All nonnegative pulse amplitudes are allowed, including zero. -/
theorem port_agree_iff (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (h0 : φ 0 = 0) :
    Agree (port a b φ) Prod.fst (port (r * a) (b / r) φ) Prod.fst (0, 0) (0, 0) ↔
      ∀ t, φ (r * t) = r * φ t := by
  constructor
  · intro h t
    have e : outside a b φ [t / a, 0, 0, 0] =
        outside (r * a) (b / r) φ [t / a, 0, 0, 0] := h _
    rw [(pulse h0 _ _ _).2, (pulse h0 _ _ _).2, mul_assoc r a,
      mul_div_cancel₀ _ ha.ne'] at e
    field_simp at e
    exact e.symm.trans (mul_comm _ _)
  · intro law
    apply agree_iff_relation.mpr
    refine ⟨fun x y => x.1 = y.1 ∧ y.2 = r * x.2, ⟨rfl, by simp⟩,
      fun _ _ h => h.1, ?_⟩
    rintro u x y ⟨hx, hy⟩
    dsimp only [port]
    rw [hy, hx, law, ← mul_assoc (b / r), div_mul_cancel₀ _ hr.ne']
    exact ⟨rfl, by ring⟩

/-- A finite gain at vanishing amplitude upgrades agreement for even a single
nontrivial scaling to a linear response at every amplitude. Order the two
preparations so the outgoing gain increases. -/
theorem port_agree_iff_linear (ha : 0 < a) (hb : 0 < b) (hr : 1 < r) (h0 : φ 0 = 0)
    (gain : Tendsto (fun t => φ t / t) (𝓝[>] 0) (𝓝 c)) :
    Agree (port a b φ) Prod.fst (port (r * a) (b / r) φ) Prod.fst (0, 0) (0, 0) ↔
      ∀ t, φ t = c * t := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [port_agree_iff ha hb hr0 h0]
  constructor
  · intro law t
    rcases (show 0 ≤ t from bot_le).eq_or_lt with ht | ht
    · simp [← ht, h0]
    have hpow (n : ℕ) (s : ℝ≥0) : φ (r ^ n * s) = r ^ n * φ s := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', mul_assoc, law, ih, mul_assoc]
    have hx : Tendsto (fun n : ℕ => r⁻¹ ^ n * t) atTop (𝓝[>] 0) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr
        (.of_forall fun n => mul_pos (pow_pos (inv_pos.mpr hr0) n) ht)⟩
      simpa only [zero_mul] using
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ hr)).mul_const t
    have he (n : ℕ) : φ (r⁻¹ ^ n * t) / (r⁻¹ ^ n * t) = φ t / t := by
      have hn : r ^ n ≠ 0 := pow_ne_zero n hr0.ne'
      have eq := hpow n (r⁻¹ ^ n * t)
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hn, one_mul] at eq
      rw [inv_pow, eq]
      field_simp
    have htend : Tendsto (fun _ : ℕ => φ t / t) atTop (𝓝 c) :=
      (gain.comp hx).congr he
    exact (div_eq_iff ht.ne').mp (tendsto_nhds_unique tendsto_const_nhds htend)
  · intro lin t
    rw [lin, lin t]
    ring

/-- The exposed signal and the scaled internal signal suffice. The model
retains a dynamical memory, but only the product as its gain parameter. -/
def reduced (Q c : ℝ≥0) (u : ℝ≥0) (s : ℝ≥0 × ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  (u + s.2, Q * s.1 + c * s.2)

theorem linear_reduction (a b c : ℝ≥0) :
    Agree (port a b (fun t => c * t)) Prod.fst (reduced (a * b) c) Prod.fst
      (0, 0) (0, 0) := by
  apply agree_iff_relation.mpr
  refine ⟨fun x y => x.1 = y.1 ∧ y.2 = b * x.2, ⟨rfl, by simp⟩,
    fun _ _ h => h.1, ?_⟩
  rintro u x y ⟨hx, hy⟩
  dsimp only [port, reduced]
  rw [hy, hx]
  exact ⟨rfl, by ring⟩

theorem linear_agree {a' b' : ℝ≥0} (hq : a * b = a' * b') (c : ℝ≥0) :
    Agree (port a b (fun t => c * t)) Prod.fst
      (port a' b' (fun t => c * t)) Prod.fst (0, 0) (0, 0) := by
  intro w
  rw [linear_reduction a b c w, linear_reduction a' b' c w, hq]

/-- The same port now has a quadratic internal term of strength k. -/
def quadratic (c k t : ℝ≥0) : ℝ≥0 := c * t + k * t ^ 2

theorem quadratic_pulse (a b c k v : ℝ≥0) :
    outside a b (quadratic c k) [v, 0, 0, 0] = a * b * (c * v + k * a * v ^ 2) := by
  rw [(pulse (φ := quadratic c k) (by simp [quadratic]) a b v).2]
  unfold quadratic
  ring

/-- Any positive quadratic term strictly orders all different outgoing gains
of the same positive product, with a common positive probe amplitude. -/
theorem quadratic_separates {a' b' k v : ℝ≥0} (c : ℝ≥0)
    (hq : a * b = a' * b') (hpos : 0 < a * b) (hlt : a < a') (hk : 0 < k) (hv : 0 < v) :
    outside a b (quadratic c k) [v, 0, 0, 0] <
      outside a' b' (quadratic c k) [v, 0, 0, 0] := by
  rw [quadratic_pulse, quadratic_pulse, ← hq]
  exact mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hk) (pow_pos hv 2)) _) hpos

theorem first_three_separated (c : ℝ≥0) {k : ℝ≥0} (hk : 0 < k) :
    let read := fun a b => outside a b (quadratic c k) [1, 0, 0, 0]
    read 9 121 < read 33 33 ∧ read 33 33 < read 121 9 := by
  dsimp only
  constructor <;> apply quadratic_separates <;> first | exact hk | norm_num

end ReturnPath

section LocalTest

/-- A symmetric integer action with one exceptional input. -/
def selective (x : ℕ) := if x = 17 then 9 * x + 8 else 9 * x

def selectiveStep (_ : Unit) (x : ℕ × ℕ) : ℕ × ℕ :=
  (selective x.1, selective x.2)

def squareReading (x : ℕ × ℕ) := x.1 * x.2

theorem selective_closed (x : ℕ) (h : 1 < x ∧ x % 8 = 1) :
    1 < selective x ∧ selective x % 8 = 1 := by
  unfold selective
  split <;> omega

theorem selective_agree {x y : ℕ × ℕ} (hq : squareReading x = squareReading y)
    (hx : x.1 ≠ 17 ∧ x.2 ≠ 17) (hy : y.1 ≠ 17 ∧ y.2 ≠ 17) :
    Agree selectiveStep squareReading selectiveStep squareReading x y := by
  apply agree_iff_relation.mpr
  refine ⟨fun a b => squareReading a = squareReading b ∧
    (a.1 ≠ 17 ∧ a.2 ≠ 17) ∧ (b.1 ≠ 17 ∧ b.2 ≠ 17), ⟨hq, hx, hy⟩,
    fun _ _ h => h.1, ?_⟩
  rintro u a b ⟨e, ⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩
  simp only [selectiveStep, selective, squareReading, a₁, a₂, b₁, b₂, ite_false]
  constructor
  · unfold squareReading at e
    rw [mul_mul_mul_comm, mul_mul_mul_comm 9 _ 9, e]
  · omega

/-- All three agree on every word, yet a different equal-product pair in
the same arithmetic domain separates in one step. -/
theorem local_not_global :
    let same := Agree selectiveStep squareReading selectiveStep squareReading
    same (9, 121) (33, 33) ∧ same (33, 33) (121, 9) ∧
    squareReading (9, 289) = squareReading (17, 153) ∧ ¬ same (9, 289) (17, 153) := by
  refine ⟨selective_agree rfl (by decide) (by decide),
    selective_agree rfl (by decide) (by decide), rfl, ?_⟩
  intro h
  have e := h [()]
  norm_num [run, selectiveStep, squareReading, selective] at e

end LocalTest

section Delay

/-- A single action applies the same increasing map to each coordinate.
The first increment beyond ordinary multiplication is triggered at 121·9^d. -/
def threshold (d x : ℕ) := if x < 121 * 9 ^ d then 9 * x else 9 * x + 8

def delayStep (d : ℕ) (_ : Unit) (x : ℕ × ℕ) : ℕ × ℕ :=
  (threshold d x.1, threshold d x.2)

theorem threshold_closed (d x : ℕ) (h : 1 < x ∧ x % 8 = 1) :
    1 < threshold d x ∧ threshold d x % 8 = 1 := by
  unfold threshold
  split <;> omega

theorem threshold_strict (d : ℕ) : StrictMono (threshold d) := by
  intro x y h
  unfold threshold
  split <;> split <;> omega

theorem delay_before {d a b : ℕ} (ha : a ≤ 121) (hb : b ≤ 121)
    (w : List Unit) (hw : w.length ≤ d) :
    run (delayStep d) w (a, b) = (a * 9 ^ w.length, b * 9 ^ w.length) := by
  induction w using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton w u ih =>
    simp only [List.length_append, List.length_singleton] at hw ⊢
    have under {x : ℕ} (hx : x ≤ 121) : x * 9 ^ w.length < 121 * 9 ^ d :=
      (Nat.mul_le_mul_right _ hx).trans_lt
        (Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by decide : 1 < (9 : ℕ)) hw)
          (by decide))
    rw [run_append, ih (by omega)]
    simp only [run, delayStep, threshold, ite_eq_left (under ha), ite_eq_left (under hb),
      pow_succ]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)

/-- The reading is the squared height. -/
def delayReading (d : ℕ) (w : List Unit) (a b : ℕ) : ℕ :=
  let x := run (delayStep d) w (a, b)
  x.1 * x.2

theorem first_three_before {d : ℕ} (w : List Unit) (hw : w.length ≤ d) :
    delayReading d w 9 121 = delayReading d w 33 33 ∧
    delayReading d w 33 33 = delayReading d w 121 9 := by
  unfold delayReading
  rw [delay_before (by decide) (by decide) w hw, delay_before (by decide) (by decide) w hw,
    delay_before (by decide) (by decide) w hw]
  dsimp only
  constructor <;> ring

/-- No universal finite test horizon works. For every d the three starts agree
up to d, then the two outer squared heights exceed the central one by 648·9^d. -/
theorem first_three_after {d : ℕ} (w : List Unit) (hw : w.length = d) :
    let read := delayReading d (w ++ [()])
    read 9 121 = read 33 33 + 648 * 9 ^ d ∧
    read 121 9 = read 9 121 ∧ read 33 33 < read 9 121 := by
  dsimp only [delayReading]
  simp only [run_append]
  rw [delay_before (by decide) (by decide) w hw.le,
    delay_before (by decide) (by decide) w hw.le,
    delay_before (by decide) (by decide) w hw.le, hw]
  have h : 0 < (9 : ℕ) ^ d := pow_pos (by decide) d
  have h9 := Nat.mul_lt_mul_of_pos_right (by decide : 9 < 121) h
  have h33 := Nat.mul_lt_mul_of_pos_right (by decide : 33 < 121) h
  simp only [run, delayStep, threshold, ite_eq_left h9, ite_eq_left h33, lt_self_iff_false,
    ite_false]
  have e : 9 * (9 * 9 ^ d) * (9 * (121 * 9 ^ d) + 8) =
      9 * (33 * 9 ^ d) * (9 * (33 * 9 ^ d)) + 648 * 9 ^ d := by ring
  exact ⟨e, mul_comm _ _, e.symm ▸ Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) h)⟩

end Delay

end TriOctagon.SRGObservation
