module

public import TriOctagon.HistoryRows

/-! HISTORY §§5–5.1. Positive normal binary64 arithmetic for the two
historical clock expressions. Values are stored as multiples of 2⁻⁵⁹.
This checker only covers the nonnegative operands below. -/
@[expose] public section
namespace TriOctagon.ObserverClock

def unit : ℕ := 2^59

/-- Round the fraction n/d to a nearest integer, choosing even at a tie. -/
def nearest (n d : ℕ) : ℕ :=
  let q := n / d
  let r := n % d
  if d < 2*r ∨ (d = 2*r ∧ q%2 = 1) then q+1 else q

/-- For a positive normal number n/d times 2⁻⁵⁹, validate the input
binade and the rounding error and parity at the given spacing. -/
def check (n d spacing rounded : ℕ) : Bool :=
  let delta := rounded*d - n + (n - rounded*d)
  decide (0 < d ∧ spacing = 2^spacing.log2 ∧ spacing.log2 ≤ 13 ∧
    2^52*spacing*d ≤ n ∧ n < 2^53*spacing*d ∧ rounded%spacing = 0 ∧
    2*delta ≤ spacing*d ∧ (2*delta = spacing*d → (rounded/spacing)%2 = 0))

def literal (p q spacing : ℕ) := nearest (unit*p) (q*spacing) * spacing
def tick := literal 1 10 8
def decay := literal 99 100 64
def innovation := literal 1 100 1

theorem decimals :
    check unit 10 8 tick = true ∧ check (unit*99) 100 64 decay = true ∧
    check unit 100 1 innovation = true ∧
    tick = 0x1999999999999a * 8 ∧ decay = 0x1fae147ae147ae * 64 ∧
    innovation = 0x147ae147ae147b := by decide +kernel

theorem literal_difference :
    check (unit - decay) 1 1 (unit - decay) = true ∧
    unit - decay = innovation + 5 := by decide +kernel

def spacing (n : ℕ) := 2^(n.log2-52)
def round (n : ℕ) := nearest n (spacing n) * spacing n
def direct (i : ℕ) := round (i*tick)
def advance (t : ℕ) := round (t+tick)
def repeated (i : ℕ) := advance^[i] 0

theorem first_split :
    (∀ i : Fin 6, repeated i.val = direct i.val) ∧
    repeated 6 + 64 = direct 6 ∧
    repeated 8 = 0x19999999999999 * 64 ∧ direct 8 = 0x1999999999999a * 64 := by
  decide +kernel

structure Census where
  clock : ℕ
  earlier : ℕ
  later : ℕ
  ok : Bool

def sweep : ℕ → Census
  | 0 => ⟨0,0,0,true⟩
  | i+1 =>
    let c := sweep i
    let a := c.clock + tick
    let b := (i+1)*tick
    let r := round a
    let s := round b
    ⟨r, c.earlier + (if r < s then 1 else 0), c.later + (if s < r then 1 else 0),
      c.ok && check a 1 (spacing a) r && check b 1 (spacing b) s⟩

theorem clock_eq (i : ℕ) : (sweep i).clock = repeated i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change advance (sweep i).clock = advance^[i+1] 0
    rw [Function.iterate_succ_apply',ih]
    rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem survey :
    (sweep 1024).ok = true ∧ (sweep 1024).earlier = 422 ∧
    (sweep 1024).later = 587 ∧ (sweep 1024).clock = 0x3333333333325a000 := by
  decide +kernel

theorem checked (i : ℕ) (hi : i < 1024) :
    check (repeated i + tick) 1 (spacing (repeated i + tick)) (repeated (i+1)) = true ∧
    check ((i+1)*tick) 1 (spacing ((i+1)*tick)) (direct (i+1)) = true := by
  have aux (n : ℕ) (hn : i < n) (h : (sweep n).ok = true) :
      check (repeated i + tick) 1 (spacing (repeated i + tick)) (repeated (i+1)) = true ∧
      check ((i+1)*tick) 1 (spacing ((i+1)*tick)) (direct (i+1)) = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      simp only [sweep,Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with hni|hni
      · subst n
        rw [clock_eq] at h
        rw [show repeated (i+1) = advance (repeated i) from Function.iterate_succ_apply' _ _ _]
        exact ⟨h.1.2,h.2⟩
      · exact ih hni h.1.1
  exact aux 1024 hi survey.1

theorem count_eq (n : ℕ) :
    (sweep n).earlier =
      ((List.range n).filter fun i => repeated (i+1) < direct (i+1)).length ∧
    (sweep n).later =
      ((List.range n).filter fun i => direct (i+1) < repeated (i+1)).length := by
  induction n with
  | zero => constructor <;> rfl
  | succ n ih =>
    have he : repeated (n+1) = round (repeated n + tick) := Function.iterate_succ_apply' _ _ _
    simp only [sweep, List.range_succ, List.filter_append, List.length_append,
      clock_eq, ← he, ih.1, ih.2, direct, List.filter_cons, List.filter_nil]
    constructor <;> split <;> simp_all

theorem comparisons :
    ((List.range 1024).filter fun i => repeated (i+1) < direct (i+1)).length = 422 ∧
    ((List.range 1024).filter fun i => direct (i+1) < repeated (i+1)).length = 587 := by
  rw [← (count_eq _).1, ← (count_eq _).2]
  exact ⟨survey.2.1,survey.2.2.1⟩

noncomputable def time (t : ℕ) : ℝ := t / (unit:ℝ)
noncomputable def observer (t : ℝ) := time (advance ⌊t * unit⌋₊)

theorem decode (i : ℕ) : observer^[i] 0 = time (repeated i) := by
  induction i with
  | zero => change (0:ℝ) = (↑(0:ℕ):ℝ) / (unit:ℝ); simp
  | succ i ih =>
    have hu : (unit:ℝ) ≠ 0 := by norm_num [unit]
    rw [Function.iterate_succ_apply',ih,observer]
    unfold time
    rw [div_mul_cancel₀ _ hu,Nat.floor_natCast]
    rw [show repeated (i+1) = advance (repeated i) from Function.iterate_succ_apply' _ _ _]

theorem terminal (a : Historical.Profile) (x : Historical.Tri) (m : HistoryRows.Mode) :
    (HistoryRows.archive a x m observer 8).2.t = time (0x19999999999999 * 64) ∧
    (HistoryRows.archive a x m observer 8).2.t ≠ time (direct 8) := by
  simp only [HistoryRows.archive, HistoryRows.matched, HistoryRows.sample, decode,
    first_split.2.2.1, first_split.2.2.2]
  norm_num [time,unit]

end TriOctagon.ObserverClock
