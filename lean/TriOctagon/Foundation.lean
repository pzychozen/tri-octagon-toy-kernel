module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-! Two distinct source models from SRG I. -/

@[expose] public section
noncomputable section
namespace TriOctagon.Foundation

def phi : ℝ := (1 + Real.sqrt 5)/2
def compress (t x : ℝ) := if x < t then x else phi⁻¹*x

theorem phi_sq : phi^2 = phi + 1 := by
  unfold phi
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem phi_pos : 0 < phi := by unfold phi; positivity

private theorem upper (b y : ℝ) : y = phi⁻¹*(y+b) ↔ y = phi*b := by
  rw [inv_mul_eq_div,eq_div_iff phi_pos.ne',mul_comm y]
  constructor
  · intro h
    linear_combination phi*h - y*phi_sq
  · intro h
    rw [h]
    linear_combination b*phi_sq

theorem roots (b t y : ℝ) : y = compress t (y+b) ↔
    (b = 0 ∧ y < t) ∨ (t ≤ phi^2*b ∧ y = phi*b) := by
  have he : phi^2*b = phi*b + b := by rw [phi_sq]; ring
  rw [he,compress]
  split
  · constructor
    · intro h
      left
      constructor <;> linarith
    · rintro (⟨rfl,_⟩|⟨_,h⟩) <;> linarith
  · rw [upper]
    constructor
    · intro h
      exact Or.inr ⟨by linarith,h⟩
    · rintro (⟨rfl,_⟩|⟨_,h⟩) <;> linarith

theorem missing {b t : ℝ} (hb : b ≠ 0) (ht : b < t / phi^2) :
    ¬ ∃ y, y = compress t (y+b) := by
  obtain h := (lt_div_iff₀ (pow_pos phi_pos 2)).mp ht
  rintro ⟨y,hy⟩
  rcases (roots b t y).mp hy with hl|hu
  · exact hb hl.1
  · rw [mul_comm] at h
    exact (not_lt_of_ge hu.1) h

theorem continuum {t : ℝ} (ht : 0 < t) (y : ℝ) : y = compress t (y+0) ↔ y < t := by
  rw [roots]
  simp [not_le.mpr ht]

theorem unique {b t : ℝ} (ht : 0 < t) (hb : t/phi^2 ≤ b) (y : ℝ) :
    y = compress t (y+b) ↔ y = phi*b := by
  have hx := (div_le_iff₀ (pow_pos phi_pos 2)).mp hb
  rw [mul_comm] at hx
  have hn : 0 < b := (div_pos ht (pow_pos phi_pos 2)).trans_le hb
  simp [roots,hn.ne',hx]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def block (A D K : V →ₗ[ℝ] V) (p : V × V) := (A p.1 + K p.2,K p.1 + D p.2)
def swap (p : V × V) := (p.2,p.1)
def quarter (p : V × V) := (-p.2,p.1)

theorem exchange (A D K : V →ₗ[ℝ] V) :
    Function.Commute swap (block A D K) ↔ A = D := by
  constructor
  · intro h
    ext v
    simpa [swap,block] using congrArg Prod.fst (h (0,v)) |>.symm
  · rintro rfl p
    simp [swap,block,add_comm]

theorem quarter_turn (A D K : V →ₗ[ℝ] V) :
    Function.Commute quarter (block A D K) ↔ A = D ∧ K = 0 := by
  constructor
  · intro h
    constructor
    · ext v
      simpa [quarter,block] using congrArg Prod.snd (h (v,0))
    · ext v
      have hn : -(K v) = K v := by simpa [quarter,block] using congrArg Prod.fst (h (v,0))
      have hz : (2:ℝ) • K v = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero]; exact hn
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨rfl,rfl⟩ p
    simp [quarter,block]

theorem printed_operators (W : V →ₗ[ℝ] V) :
    (0.85:ℝ) • LinearMap.id + (0.15:ℝ) • W =
    (0.925:ℝ) • LinearMap.id + (0.075:ℝ) • W ↔ W = LinearMap.id := by
  constructor
  · intro h
    have hz : (0.075:ℝ) • (W - LinearMap.id) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  · rintro rfl
    module

end TriOctagon.Foundation
