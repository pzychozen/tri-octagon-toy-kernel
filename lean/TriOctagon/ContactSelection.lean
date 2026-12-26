module

public import TriOctagon.Panel

/-!
Expected continuous contact of three equal-width windows. The harmonic amplitude
is R sin(W/2)/π for the NGI 15 protocol. These statements assume the supplied
forecast. Neither packet decoding accuracy nor calibration follows from them.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.ContactSelection
open Crystal (Panel)
open Interference (weight)
open scoped ComplexConjugate

def dot (a b : Panel) := (weight a * conj (weight b)).re

theorem same (a : Panel) : dot a a = 1 := by
  rw [dot, Complex.mul_conj, Interference.weight_unit]
  simp

theorem other {a b : Panel} (h : a ≠ b) : dot a b = -(1/2) := by
  cases a <;> cases b <;> try exact (h rfl).elim
  all_goals norm_num [dot, Interference.panel_weights, Interference.row, Interference.omega,
      Complex.mul_re]
  all_goals linear_combination (-1/4)*Crystal.sqrt_three_sq

def score (base amp a b f : ℝ) (dir : Panel) :=
  a*(base + amp*dot dir .A) + b*(base + amp*dot dir .B) + f*(base + amp*dot dir .C)

def skip (base amp a b f : ℝ) := score base (-amp) a b f .A
def favor (base amp a b f : ℝ) := score base amp a b f .C

theorem skip_formula (base amp a b f : ℝ) :
    skip base amp a b f = a*(base-amp) + (b+f)*(base+amp/2) := by
  unfold skip score
  rw [same,other (show Panel.A ≠ .B by intro e; cases e), other (show Panel.A ≠ .C by intro e; cases e)]
  ring

theorem favor_formula (base amp a b f : ℝ) :
    favor base amp a b f = (a+b)*(base-amp/2) + f*(base+amp) := by
  unfold favor score
  rw [same,other (show Panel.C ≠ .A by intro e; cases e), other (show Panel.C ≠ .B by intro e; cases e)]
  ring

theorem skip_gain (base amp a b f : ℝ) (h : a+b+f = 1) :
    skip base amp a b f - base = amp/2 * (1-3*a) := by
  rw [skip_formula,show f = 1-a-b by linarith]
  ring

theorem skip_better_uniform (base amp a b f : ℝ) (h : a+b+f = 1) (p : 0 < amp) :
    base < skip base amp a b f ↔ a < 1/3 := by
  rw [← sub_pos, skip_gain _ _ _ _ _ h, mul_pos_iff_of_pos_left (half_pos p)]
  constructor <;> intro <;> linarith

theorem skip_over_favor (base amp a b f : ℝ) (h : a+b+f = 1) :
    skip base amp a b f - favor base amp a b f = amp/2 * (3*b-1) := by
  rw [skip_formula,favor_formula,show f = 1-a-b by linarith]
  ring

theorem skip_better_favorite (base amp a b f : ℝ) (h : a+b+f = 1) (p : 0 < amp) :
    favor base amp a b f < skip base amp a b f ↔ 1/3 < b := by
  rw [← sub_pos, skip_over_favor _ _ _ _ _ h, mul_pos_iff_of_pos_left (half_pos p)]
  constructor <;> intro <;> linarith

/-- Gains against the shared favorite for the reflected 50/45/5 traffic pair. -/
def gainA (base amp q : ℝ) :=
  skip base amp ((9-8*q)/20) ((1+8*q)/20) (1/2) -
    favor base amp ((9-8*q)/20) ((1+8*q)/20) (1/2)
def gainB (base amp q : ℝ) := gainA base amp (1-q)

theorem formulaA (base amp q : ℝ) : gainA base amp q = amp * (24*q-17)/40 := by
  rw [gainA,skip_over_favor _ _ _ _ _ (by ring)]
  ring

theorem formulaB (base amp q : ℝ) : gainB base amp q = amp * (7-24*q)/40 := by
  rw [gainB, formulaA]
  ring

theorem selectA (base amp q : ℝ) (h : 0 < amp) :
    0 < gainA base amp q ↔ 17/24 < q := by
  rw [formulaA,lt_div_iff₀ (by norm_num : (0:ℝ)<40),zero_mul,mul_pos_iff_of_pos_left h]
  constructor <;> intro <;> linarith

theorem selectB (base amp q : ℝ) (h : 0 < amp) :
    0 < gainB base amp q ↔ q < 7/24 := by
  rw [gainB, selectA _ _ _ h]
  constructor <;> intro <;> linarith

theorem fallback (base amp q : ℝ) (h : 0 < amp) :
    gainA base amp q ≤ 0 ∧ gainB base amp q ≤ 0 ↔ 7/24 ≤ q ∧ q ≤ 17/24 := by
  rw [← not_lt,← not_lt (b:=gainB _ _ _),selectA _ _ _ h,selectB _ _ _ h,
    not_lt,not_lt,and_comm]

/-- An interval of forecasts supports one uniformly profitable lesson exactly
    when its nearest endpoint clears that lesson's threshold. -/
theorem robust (base amp lo hi : ℝ) (p : 0 < amp) (h : lo ≤ hi) :
    ((∀ q, lo ≤ q → q ≤ hi → 0 < gainA base amp q) ∨
     (∀ q, lo ≤ q → q ≤ hi → 0 < gainB base amp q)) ↔ 17/24 < lo ∨ hi < 7/24 := by
  simp only [selectA _ _ _ p,selectB _ _ _ p]
  constructor
  · rintro (a|b)
    · exact .inl (a lo le_rfl h)
    · exact .inr (b hi h le_rfl)
  · rintro (a|b)
    · exact .inl fun _ x _ => lt_of_lt_of_le a x
    · exact .inr fun _ _ x => lt_of_le_of_lt x b

/-- When q = 1/2 even a randomized choice between lessons loses amp/8
    per prediction. Mixing in fallback has zero gain on fallback turns. -/
theorem fair_cost (base amp pickA pickB : ℝ) :
    pickA * gainA base amp (1/2) + pickB * gainB base amp (1/2) =
    -(pickA + pickB) * amp/8 := by
  rw [formulaA,formulaB]
  ring

theorem weaker_split (base amp q : ℝ) (p : 0 < amp) :
    favor base amp ((9-6*q)/25) ((3+6*q)/25) (13/25) <
    skip base amp ((9-6*q)/25) ((3+6*q)/25) (13/25) ↔ 8/9 < q := by
  rw [skip_better_favorite _ _ _ _ _ (by ring) p]
  constructor <;> intro <;> linarith

end TriOctagon.ContactSelection
