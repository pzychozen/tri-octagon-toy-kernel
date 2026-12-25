module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Source-off characteristic profiles and route accounting

Take the paper's translated characteristic representation as given on the
source-off interval. Time is measured from its start. For point-cut results
we use continuous representatives, as provided by the paper's trace convention.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Recirc

open intervalIntegral

structure Loop where
  L : ℝ
  c : ℝ
  length_pos : 0 < L
  speed_pos : 0 < c
  plus : ℝ → ℝ
  minus : ℝ → ℝ
  plus_period : Function.Periodic plus L
  minus_period : Function.Periodic minus L

def density (w : ℝ → ℝ) (x : ℝ) : ℝ := w x ^ 2 / 2

def stock (L : ℝ) (w : ℝ → ℝ) : ℝ := ∫ s in (0:ℝ)..L, density w s

theorem density_period {w : ℝ → ℝ} {L : ℝ} (h : Function.Periodic w L) :
    Function.Periodic (density w) L := by
  intro x
  rw [density, density, h x]

theorem shifted_stock {w : ℝ → ℝ} {L : ℝ} (h : Function.Periodic w L) (d : ℝ) :
    stock L (fun s => w (s+d)) = stock L w := by
  change (∫ s in (0:ℝ)..L, density w (s+d)) = ∫ s in (0:ℝ)..L, density w s
  rw [integral_comp_add_right, zero_add, add_comm L d,
      (density_period h).intervalIntegral_add_eq d 0, zero_add]

end TriOctagon.Recirc

namespace TriOctagon.Recirc.Loop

open intervalIntegral

variable (R : Loop)

def period := R.L / R.c
def right (t s : ℝ) := R.plus (s - R.c*t)
def left (t s : ℝ) := R.minus (s + R.c*t)
def fields (t s : ℝ) : ℝ × ℝ :=
  ((R.right t s + R.left t s) / Real.sqrt 2, (R.right t s - R.left t s) / Real.sqrt 2)

theorem one_turn : R.c * R.period = R.L := mul_div_cancel₀ _ R.speed_pos.ne'

theorem recur (t : ℝ) :
    R.right (t + R.period) = R.right t ∧ R.left (t + R.period) = R.left t := by
  constructor
  · funext s
    unfold right
    rw [mul_add, R.one_turn, ← sub_sub]
    exact (show R.plus (s - R.c*t) = R.plus (s - R.c*t - R.L) by
      simpa only [sub_add_cancel] using R.plus_period (s - R.c*t - R.L)).symm
  · funext s
    unfold left
    rw [mul_add, R.one_turn, ← add_assoc, R.minus_period]

theorem fields_recur (t : ℝ) : R.fields (t + R.period) = R.fields t := by
  funext s
  unfold fields
  rw [(R.recur t).1, (R.recur t).2]

theorem stocks (t : ℝ) :
    stock R.L (R.right t) = stock R.L R.plus ∧ stock R.L (R.left t) = stock R.L R.minus :=
  ⟨by unfold right; simpa only [sub_eq_add_neg] using shifted_stock R.plus_period (-(R.c*t)),
   shifted_stock R.minus_period (R.c*t)⟩

def jPlus (s t : ℝ) := R.c * density (R.right t) s
def jMinus (s t : ℝ) := R.c * density (R.left t) s

/-- Increasing spatial direction. The moving profile meets the cut in reverse order. -/
theorem cut_plus (s t : ℝ) :
    (∫ u in t..t+R.period, R.jPlus s u) = stock R.L (R.right t) := by
  rw [(R.stocks t).1]
  change (∫ u in t..t+R.period, R.c * density R.plus (s - R.c*u)) =
    ∫ x in (0:ℝ)..R.L, density R.plus x
  rw [integral_const_mul, ← smul_eq_mul, smul_integral_comp_sub_mul, mul_add, R.one_turn,
      ← sub_sub]
  simpa only [sub_add_cancel, zero_add] using
    (density_period R.plus_period).intervalIntegral_add_eq (s-R.c*t-R.L) 0

theorem cut_minus (s t : ℝ) :
    (∫ u in t..t+R.period, R.jMinus s u) = stock R.L (R.left t) := by
  rw [(R.stocks t).2]
  change (∫ u in t..t+R.period, R.c * density R.minus (s + R.c*u)) =
    ∫ x in (0:ℝ)..R.L, density R.minus x
  rw [integral_const_mul, ← smul_eq_mul, smul_integral_comp_add_mul, mul_add, R.one_turn,
      ← add_assoc, (density_period R.minus_period).intervalIntegral_add_eq _ 0, zero_add]

theorem throughput (hp : Continuous R.plus) (hm : Continuous R.minus) (s t : ℝ) :
    (∫ u in t..t+R.period, R.jPlus s u + R.jMinus s u) =
        stock R.L (R.right t) + stock R.L (R.left t) ∧
    (∫ u in t..t+R.period, R.jPlus s u - R.jMinus s u) =
        stock R.L (R.right t) - stock R.L (R.left t) := by
  have cp : Continuous (R.jPlus s) := by
    unfold jPlus density right
    exact continuous_const.mul (((hp.comp
      (continuous_const.sub (continuous_const.mul continuous_id'))).pow 2).div_const _)
  have cm : Continuous (R.jMinus s) := by
    unfold jMinus density left
    exact continuous_const.mul (((hm.comp
      (continuous_const.add (continuous_const.mul continuous_id'))).pow 2).div_const _)
  rw [integral_add (cp.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
      integral_sub (cp.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
      R.cut_plus, R.cut_minus]
  exact ⟨rfl, rfl⟩

def energy (t s : ℝ) := ((R.fields t s).1 ^ 2 + (R.fields t s).2 ^ 2) / 2
def current (t s : ℝ) := R.c * (R.fields t s).1 * (R.fields t s).2

theorem energy_eq (t s : ℝ) :
    R.energy t s = density (R.right t) s + density (R.left t) s := by
  unfold energy fields density
  dsimp only
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem current_eq (t s : ℝ) : R.current t s = R.jPlus s t - R.jMinus s t := by
  unfold current fields jPlus jMinus density
  dsimp only
  rw [mul_assoc, div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem field_throughput (hp : Continuous R.plus) (hm : Continuous R.minus) (s t : ℝ) :
    (∫ u in t..t+R.period, R.c * R.energy u s) = (∫ x in (0:ℝ)..R.L, R.energy t x) ∧
    (∫ u in t..t+R.period, R.current u s) = stock R.L (R.right t) - stock R.L (R.left t) := by
  have cp : Continuous (density (R.right t)) :=
    ((hp.comp (continuous_id'.sub continuous_const)).pow 2).div_const _
  have cm : Continuous (density (R.left t)) :=
    ((hm.comp (continuous_id'.add continuous_const)).pow 2).div_const _
  constructor
  · simp_rw [R.energy_eq, mul_add]
    rw [integral_add (cp.intervalIntegrable _ _) (cm.intervalIntegrable _ _)]
    exact (R.throughput hp hm s t).1
  · simp_rw [R.current_eq]
    exact (R.throughput hp hm s t).2

/-- Repeated cut crossings recount the same source-off storage. -/
theorem repeated (hp : Continuous R.plus) (hm : Continuous R.minus) (s t : ℝ) (m : ℕ) :
    (∫ u in t..t+m*R.period, R.c * R.energy u s) =
      m * (∫ x in (0:ℝ)..R.L, R.energy t x) := by
  have hper : Function.Periodic (fun u => R.c * R.energy u s) R.period := by
    intro u
    dsimp only [energy]
    rw [R.fields_recur]
  have hcont : Continuous (fun u => R.c * R.energy u s) := by
    simp_rw [R.energy_eq]
    have cp : Continuous (fun u => density (R.right u) s) :=
      ((hp.comp (continuous_const.sub (continuous_const.mul continuous_id'))).pow 2).div_const _
    have cm : Continuous (fun u => density (R.left u) s) :=
      ((hm.comp (continuous_const.add (continuous_const.mul continuous_id'))).pow 2).div_const _
    exact continuous_const.mul (cp.add cm)
  have h := hper.intervalIntegral_add_zsmul_eq (m : ℤ) t (fun a b => hcont.intervalIntegrable a b)
  rw [← (R.field_throughput hp hm s t).1]
  simpa only [zsmul_eq_mul, Int.cast_natCast] using h

def total (t : ℝ) := stock R.L (R.right t) + stock R.L (R.left t)

theorem depletion {t : ℝ} (h : 0 < R.total t) :
    (R.total t - R.total (t + R.period)) / R.total t = 0 ∧
    ∀ d : ℝ, 0 < d → R.total (t + R.period) ≠ (1-d) * R.total t := by
  have he : R.total (t + R.period) = R.total t := by
    unfold total
    rw [(R.recur t).1, (R.recur t).2]
  rw [he, sub_self, zero_div]
  refine ⟨rfl, fun d hd => ?_⟩
  linarith [mul_pos hd h]

end TriOctagon.Recirc.Loop

namespace TriOctagon.Recirc

/-- Route ledger with no additional boundary transfers. Inventory and work are signed. -/
def balance (launch ret diverted inventory work : ℝ) : Prop :=
  launch + work = ret + diverted + inventory

theorem return_ratio {q r v i w : ℝ} (hq : 0 < q) (h : balance q r v i w) :
    r / q = 1 - v / q + (w-i) / q := by
  unfold balance at h
  field_simp
  linarith

/-- Every split between diversion and temporary storage is compatible with the deficit. -/
theorem deficit_split {q d : ℝ} (hq : 0 < q) (hd' : d < 1)
    {f : ℝ} (hf : f ∈ Set.Icc 0 d) :
    0 < (1-d)*q ∧ 0 ≤ f*q ∧ 0 ≤ (d-f)*q ∧
      balance q ((1-d)*q) (f*q) ((d-f)*q) 0 ∧ (f*q)/q = f := by
  refine ⟨mul_pos (sub_pos.mpr hd') hq, mul_nonneg hf.1 hq.le,
    mul_nonneg (sub_nonneg.mpr hf.2) hq.le, ?_, mul_div_cancel_right₀ _ hq.ne'⟩
  unfold balance
  ring

theorem two_ledgers {q d : ℝ} (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) :
    balance q ((1-d)*q) (d*q) 0 0 ∧ balance q ((1-d)*q) 0 (d*q) 0 ∧
      (d*q)/q ≠ (0:ℝ)/q := by
  have a := deficit_split hq hd' (f := d) ⟨hd.le, le_rfl⟩
  have b := deficit_split hq hd' (f := 0) ⟨le_rfl, hd.le⟩
  refine ⟨by simpa using a.2.2.2.1, by simpa using b.2.2.2.1, ?_⟩
  rw [a.2.2.2.2, zero_div]
  exact hd.ne'

end TriOctagon.Recirc
