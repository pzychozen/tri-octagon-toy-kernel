module

public import TriOctagon.Panel
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
Twelve-position clocks and the NGI 14–15 experimental reader.
The fourth symbol requires a unique winning panel. The readout is
instantaneous, with later retention conditional on matched ticks and a
common unit phase on the two sums. No oscillator step is changed here.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.MemoryBranches
open Crystal (Panel)
open Interference (weight power weight_unit)
open scoped ComplexConjugate

abbrev Dial := Fin 12
abbrev Trit := Fin 3

def tick (c : Dial) (t : ℕ) : Dial := ⟨(c.val+t)%12, by omega⟩
def branch (c ref : Dial) : Trit := ⟨(c.val+12-ref.val)%3, by omega⟩
def setBranch (c ref : Dial) (k : Trit) : Dial :=
  tick c (4*((k.val+3-(branch c ref).val)%3))

theorem read_write (c ref : Dial) (k : Trit) :
    branch (setBranch c ref k) ref = k := by
  apply Fin.ext
  simp only [branch, setBranch, tick]
  omega

theorem mod_four (c ref : Dial) (k : Trit) :
    (setBranch c ref k).val % 4 = c.val % 4 := by
  simp only [setBranch, tick]
  omega

theorem matched_ticks (c ref : Dial) (t : ℕ) :
    branch (tick c t) (tick ref t) = branch c ref := by
  apply Fin.ext
  simp only [branch, tick]
  omega

theorem unmatched_ticks (c ref : Dial) (t s : ℕ) :
    branch (tick c t) (tick ref s) = branch c ref ↔ t % 3 = s % 3 := by
  rw [Fin.ext_iff]
  simp only [branch, tick]
  omega

theorem unique_dial (c d ref : Dial)
    (h : c.val%4 = d.val%4) (hb : branch c ref = branch d ref) : c = d := by
  rw [Fin.ext_iff] at hb ⊢
  simp only [branch] at hb
  omega

theorem last_write (c ref : Dial) (a b : Trit) :
    setBranch (setBranch c ref a) ref b = setBranch c ref b := by
  apply unique_dial _ _ ref
  · simp only [mod_four]
  · simp only [read_write]

def drive (φ : ℝ) (n : ℕ) : ℝ := Real.cos (3*((n:ℝ)*Real.pi/6 - φ))

theorem drive_remainder (φ : ℝ) (n : ℕ) : drive φ n = drive φ (n%4) := by
  have e : (n:ℝ) = ((n%4:ℕ):ℝ) + 4*((n/4:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div n 4).symm
  unfold drive
  conv => lhs; rw [e]
  rw [show 3 * ((((n%4:ℕ):ℝ) + 4*((n/4:ℕ):ℝ)) * Real.pi / 6 - φ) =
      3 * (((n%4:ℕ):ℝ) * Real.pi / 6 - φ) + ((n/4:ℕ):ℝ) * (2*Real.pi) by ring]
  exact Real.cos_add_nat_mul_two_pi _ _

theorem drive_unchanged (φ : ℝ) (c ref : Dial) (k : Trit) (t : ℕ) :
    drive φ (tick (setBranch c ref k) t).val = drive φ (tick c t).val := by
  have e : (tick (setBranch c ref k) t).val%4 = (tick c t).val%4 := by
    have h := mod_four c ref k
    simp only [tick]
    omega
  exact (drive_remainder φ _).trans (by rw [e]; exact (drive_remainder φ _).symm)

def spin : Panel → Panel → Panel
  | .A, p => p
  | .B, .A => .B
  | .B, .B => .C
  | .B, .C => .A
  | .C, .A => .C
  | .C, .B => .A
  | .C, .C => .B

theorem spin_weight (j p : Panel) : weight (spin j p) = weight j * weight p := by
  cases j <;> cases p <;> apply Complex.ext <;>
    norm_num [Interference.panel_weights, Interference.row, Interference.omega, spin] <;>
    ring_nf <;> rw [Crystal.sqrt_three_sq] <;> ring

def wins (a b : ℂ) (i : Panel) : Prop := ∀ j, j ≠ i → power a b j < power a b i

theorem winners_unique {a b : ℂ} {i j : Panel}
    (hi : wins a b i) (hj : wins a b j) : i = j := by
  by_contra h
  exact (lt_asymm (hi j (Ne.symm h))) (hj i h)

theorem rotate_power (a b : ℂ) (j p : Panel) :
    power (weight j*a) b (spin j p) = power a b p := by
  rw [power, spin_weight, mul_assoc, ← mul_add, Complex.normSq_mul, weight_unit, one_mul]
  rfl

/-- Replacement turns one whole component of the previous relative measurements. -/
def point (a : ℂ) (old new : Panel) := weight new * (conj (weight old) * a)

theorem redirect {a b : ℂ} {i : Panel} (hi : wins a b i) (j : Panel) :
    wins (point a i j) b j := by
  have unit : weight i * (conj (weight i) * a) = a := by
    rw [← mul_assoc, Complex.mul_conj, weight_unit, Complex.ofReal_one, one_mul]
  have eq (k : Panel) : power (point a i j) b (spin j k) = power a b (spin i k) := by
    unfold point
    rw [rotate_power, ← rotate_power (conj (weight i)*a) b i k, unit]
  have base : ∀ p, spin p .A = p := by intro p; cases p <;> rfl
  intro l hl
  have surj : ∀ m n : Panel, ∃ k, spin m k = n := by
    intro m n
    cases m <;> cases n <;> first | exact ⟨.A,rfl⟩ | exact ⟨.B,rfl⟩ | exact ⟨.C,rfl⟩
  obtain ⟨k,rfl⟩ := surj j l
  have neq : spin i k ≠ i := by
    have hk : k ≠ .A := fun h => hl (by rw [h,base])
    cases k <;> cases i <;> simp_all [spin]
  have atA := eq .A
  rw [base,base] at atA
  rw [eq,atA]
  exact hi _ neq

/-- Order is lesson A, lesson B, tendency, previous vote.
    The calendar coordinates are c6,c2,c4, and the untouched c3,c1. -/
abbrev Word := Trit × Trit × Trit × Trit
abbrev Dials := Dial × Dial × Dial × Dial × Dial
def panel (k : Trit) : Panel := ![Panel.A,Panel.B,Panel.C] k

theorem panel_inj : Function.Injective panel := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [panel] at h ⊢

def write (c : Dials) (w : Word) : Dials :=
  (setBranch c.1 c.2.2.2.1 w.1, setBranch c.2.1 c.2.2.2.1 w.2.1,
   setBranch c.2.2.1 c.2.2.2.2 w.2.2.1, c.2.2.2)
def advance (c : Dials) (t : ℕ) : Dials :=
  (tick c.1 t,tick c.2.1 t,tick c.2.2.1 t,tick c.2.2.2.1 t,tick c.2.2.2.2 t)
def labels (c : Dials) : Trit × Trit × Trit :=
  (branch c.1 c.2.2.2.1,branch c.2.1 c.2.2.2.1,branch c.2.2.1 c.2.2.2.2)
def holds (c : Dials) (a b : ℂ) (w : Word) : Prop :=
  labels c = (w.1,w.2.1,w.2.2.1) ∧ wins a b (panel w.2.2.2)

theorem holds_unique {c : Dials} {a b : ℂ} {u w : Word}
    (hu : holds c a b u) (hw : holds c a b w) : u = w := by
  have h := hu.1.symm.trans hw.1
  have e := panel_inj (winners_unique hu.2 hw.2)
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2 e))

theorem store_and_read (c : Dials) (w : Word) {a b : ℂ} {i : Panel}
    (hi : wins a b i) (q : ℂ) (hq : Complex.normSq q = 1) (t : ℕ) :
    holds (advance (write c w) t) (q*point a i (panel w.2.2.2)) (q*b) w := by
  constructor
  · simp only [advance, write, labels, matched_ticks, read_write]
  · intro k hk
    rw [Interference.common_rotation _ _ q hq]
    exact redirect hi _ k hk

theorem replace_word (c : Dials) (old new : Word) {a b : ℂ}
    (h : holds c a b old) :
    holds (write c new) (point a (panel old.2.2.2) (panel new.2.2.2)) b new := by
  constructor
  · simp only [write, labels, read_write]
  · exact redirect h.2 _

theorem seed : wins 1 1 .A := by
  intro p hp
  cases p
  · exact (hp rfl).elim
  all_goals norm_num [Interference.measurement, Interference.panel_weights, Interference.row,
    Interference.omega, Interference.energy, Interference.cross]

theorem every_word (c : Dials) (w : Word) (t : ℕ) :
    ∃ x y : ℂ, holds (advance (write c w) t) x y w :=
  ⟨_, _, store_and_read c w seed 1 (by simp) t⟩

theorem tie_case (a : ℂ) (i : Panel) : ¬ wins a 0 i := by
  intro h
  have lt := h (spin .B i) (by cases i <;> simp [spin])
  simp [power] at lt

theorem redirect_gap (a b : ℂ) (i j : Panel) :
    Interference.cross (point a i j) (point b i j) = Interference.cross a b := by
  have h (x : ℂ) : point x i j = (weight j * conj (weight i)) * x := by
    rw [point, mul_assoc]
  have u : Complex.normSq (weight j * conj (weight i)) = 1 := by
    simp [Complex.normSq_mul, weight_unit]
  rw [h,h]
  exact ((Interference.same_reading ..).mp (Interference.common_rotation a b _ u)).2

theorem word_counts : Fintype.card Word = 81 ∧ Fintype.card (Word × Word) = 6561 := by
  simp [Word,Trit,Fintype.card_prod]

end TriOctagon.MemoryBranches
