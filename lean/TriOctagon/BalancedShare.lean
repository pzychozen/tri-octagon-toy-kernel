module

public import TriOctagon.Graph
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
A readout of a single complex triad and the exact motion of the isolated
graph step. Positive energy is required when interpreting fractions.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.BalancedShare
open Native
open Graph (total multiplier)

def energy (x : State 3) :=
  Complex.normSq (x 0) + Complex.normSq (x 1) + Complex.normSq (x 2)
def common (x : State 3) := Complex.normSq (total x)
def residual (x : State 3) := Complex.normSq (x 0-x 1) +
  Complex.normSq (x 1-x 2) + Complex.normSq (x 2-x 0)
def share (x : State 3) := common x / (3 * energy x)

theorem split (x : State 3) : common x + residual x = 3 * energy x := by
  simp only [common,residual,energy,total,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

theorem nonnegative (x : State 3) : 0 ≤ common x ∧ 0 ≤ residual x := by
  simp only [common,residual,Complex.normSq_eq_norm_sq]
  constructor <;> positivity

theorem residual_zero (x : State 3) : residual x = 0 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  unfold residual
  rw [add_eq_zero_iff_of_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (Complex.normSq_nonneg _),add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _)]
  simp only [Complex.normSq_eq_zero,sub_eq_zero]
  exact ⟨And.left, fun h => ⟨h, (h.1.trans h.2).symm⟩⟩

theorem complement {x : State 3} (h : 0 < energy x) :
    1-share x = residual x / (3 * energy x) := by
  rw [sub_eq_iff_eq_add,share,← add_div,add_comm,split,div_self (by positivity)]

theorem range {x : State 3} (h : 0 < energy x) : 0 ≤ share x ∧ share x ≤ 1 :=
  ⟨div_nonneg (nonnegative x).1 (by positivity),
    sub_nonneg.mp (by rw [complement h]; exact div_nonneg (nonnegative x).2 (by positivity))⟩

theorem fully_balanced {x : State 3} (h : 0 < energy x) :
    share x = 1 ↔ x 0 = x 1 ∧ x 1 = x 2 := by
  rw [eq_comm,← sub_eq_zero, complement h,div_eq_zero_iff]
  simp [ne_of_gt h,residual_zero]

def mass (x : State 3) := ‖x 0‖ + ‖x 1‖ + ‖x 2‖
def imbalanceSq (x : State 3) :=
  ((‖x 0‖ - ‖x 1‖)^2 + (‖x 1‖ - ‖x 2‖)^2 + (‖x 2‖ - ‖x 0‖)^2) / (2 * mass x ^ 2)
def alignmentSq (x : State 3) := common x / mass x ^ 2

theorem mass_pos {x : State 3} (h : 0 < energy x) : 0 < mass x := by
  by_contra! hm
  unfold mass at hm
  have a : ‖x 0‖ = 0 := by linarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg (x 2)]
  have b : ‖x 1‖ = 0 := by linarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg (x 2)]
  have c : ‖x 2‖ = 0 := by linarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg (x 2)]
  simp [energy,Complex.normSq_eq_norm_sq,a,b,c] at h

theorem factorization {x : State 3} (h : 0 < energy x) :
    share x = alignmentSq x / (1 + 2 * imbalanceSq x) := by
  have hm := mass_pos h
  have eq : 1 + 2 * imbalanceSq x = 3 * energy x / mass x ^ 2 := by
    unfold imbalanceSq
    field_simp
    simp only [mass,energy,Complex.normSq_eq_norm_sq]
    ring
  rw [eq,alignmentSq,share]
  field_simp

theorem common_step (g : ℝ) (x : State 3) : common (graph g x) = common x := by
  have e := Graph.mean_preserved g x
  unfold Graph.mean at e
  rw [common,common,(div_left_inj₀ (by norm_num : (3:ℂ) ≠ 0)).mp e]

theorem residual_step (g : ℝ) (x : State 3) :
    residual (graph g x) = multiplier g ^ 2 * residual x := by
  simp only [residual, Graph.difference,Complex.normSq_mul,Complex.normSq_ofReal]
  ring

theorem residual_after (g : ℝ) (x : State 3) (t : ℕ) :
    residual ((graph g)^[t] x) = (multiplier g ^ 2)^t * residual x := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',residual_step,ih,pow_succ' (multiplier g ^ 2) t,mul_assoc]

theorem share_after (g : ℝ) (x : State 3) (t : ℕ) :
    share ((graph g)^[t] x) = common x / (common x + (multiplier g ^ 2)^t * residual x) := by
  have k : common ((graph g)^[t] x) = common x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply',common_step,ih]
  rw [share,← split,k,residual_after]

theorem half_turn_share (x : State 3) (t : ℕ) : share ((graph (2/3))^[t] x) = share x := by
  rw [share_after, show multiplier (2/3) ^ 2 = 1 by norm_num [multiplier],one_pow,
    one_mul,split]
  rfl

theorem increase_criterion {x : State 3} (a : 0 < common x) (b : 0 < residual x) (g : ℝ) :
    share x < share (graph g x) ↔ 0 < g ∧ g < 2/3 := by
  rw [share,share,← split,← split,common_step,residual_step,
    div_lt_div_iff₀ (by positivity) (by positivity),mul_lt_mul_iff_right₀ a,
    add_lt_add_iff_left, mul_lt_iff_lt_one_left b]
  unfold multiplier
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg g,sq_nonneg (g-2/3)]
  · rintro ⟨u,v⟩
    nlinarith [mul_pos u (sub_pos.mpr v)]

end TriOctagon.BalancedShare
