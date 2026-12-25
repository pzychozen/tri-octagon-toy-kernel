module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.FieldSimp

/-!
# Certifying the six places used in the raw maximum proof

The positive real series ∑ₙ≥₁ n⁻³ defines ζ(3) here. A rational comparison
of its tail after 24 terms suffices for the needed digits of γ.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Digits
open Filter Topology
open scoped Real

def term (n : ℕ) : ℝ := 1/((n:ℝ)+1)^3
def zetaThree := ∑' n, term n
def phi := (1 + Real.sqrt 5)/2
def product := π * Real.exp 1 * phi
def gamma := zetaThree/product

private def F (i : ℕ) : ℝ := 1 / (2*((i:ℝ)+24)*((i:ℝ)+25))

private theorem telescope_term (i : ℕ) :
    624/625 * (F i - F (i+1)) ≤ term (i+24) ∧ term (i+24) ≤ F i - F (i+1) := by
  have he : F i - F (i+1) = 1 / (((i:ℝ)+24)*(i+25)*(i+26)) := by
    unfold F
    push_cast
    field_simp
    ring
  rw [he, term]
  push_cast
  have hi : 0 ≤ (i:ℝ) := by positivity
  constructor <;> field_simp <;> nlinarith [pow_nonneg hi 3]

private theorem telescope_bounds (n : ℕ) :
    624/625 * (F 0 - F n) ≤ ∑ i ∈ Finset.range n, term (i+24) ∧
    (∑ i ∈ Finset.range n, term (i+24)) ≤ F 0 - F n := by
  rw [← Finset.sum_range_sub', Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => (telescope_term i).1),
    Finset.sum_le_sum (fun i _ => (telescope_term i).2)⟩

private theorem tail_summable : Summable (fun i => term (i+24)) := by
  apply summable_of_sum_range_le (c := F 0) (fun i => by unfold term; positivity)
  intro n
  exact (telescope_bounds n).2.trans (sub_le_self _ (by unfold F; positivity))

theorem series_summable : Summable term := (summable_nat_add_iff 24).mp tail_summable

private theorem tail_bounds :
    (624/625 : ℝ)*(1/1200) ≤ ∑' i, term (i+24) ∧ (∑' i, term (i+24)) ≤ 1/1200 := by
  have ht : Tendsto F atTop (𝓝 0) := by
    have hp : Tendsto (fun i : ℕ => 2*((i:ℝ)+24)*(i+25)) atTop atTop :=
      tendsto_atTop_mono (fun i => by nlinarith [show 0 ≤ (i:ℝ) by positivity])
        tendsto_natCast_atTop_atTop
    change Tendsto (fun i : ℕ => 1 / (2*((i:ℝ)+24)*((i:ℝ)+25))) atTop (𝓝 0)
    simpa only [one_div, Pi.inv_def] using hp.inv_tendsto_atTop
  have he : Tendsto (fun n => F 0 - F n) atTop (𝓝 (1/1200)) := by
    have h := (tendsto_const_nhds (x := F 0)).sub ht
    simpa only [sub_zero,show F 0 = 1/1200 by norm_num [F]] using h
  have hs := tail_summable.hasSum.tendsto_sum_nat
  exact ⟨le_of_tendsto_of_tendsto' (he.const_mul (624/625)) hs (fun n => (telescope_bounds n).1),
    le_of_tendsto_of_tendsto' hs he (fun n => (telescope_bounds n).2)⟩

set_option maxHeartbeats 1200000 in
theorem zeta_bounds : 1.202056 < zetaThree ∧ zetaThree < 1.202058 := by
  rw [zetaThree, ← series_summable.sum_add_tsum_nat_add 24]
  have hsmall : (1.2012242:ℝ) < ∑ i ∈ Finset.range 24, term i ∧
      (∑ i ∈ Finset.range 24, term i) < 1.2012243 := by
    norm_num [Finset.sum_range_succ,term]
  constructor <;> linarith only [hsmall.1,hsmall.2,tail_bounds.1,tail_bounds.2]

theorem phi_bounds : 1.618033 < phi ∧ phi < 1.618034 := by
  unfold phi
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

theorem product_bounds : 13.81756 < product ∧ product < 13.81759 := by
  unfold product
  have he : 2.718281 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have he' : Real.exp 1 < 2.718282 := by linarith only [Real.exp_one_lt_d9]
  have hp : 0 < phi := by linarith only [phi_bounds.1]
  constructor
  · calc
      _ < 3.141592 * 2.718281 * (1.618033:ℝ) := by norm_num
      _ < _ := by gcongr; exact Real.pi_gt_d6; exact phi_bounds.1
  · calc
      _ < 3.141593 * 2.718282 * (1.618034:ℝ) := by gcongr; exact Real.pi_lt_d6; exact phi_bounds.2
      _ < _ := by norm_num

theorem gamma_bounds : 0.086994 < gamma ∧ gamma < 0.086995 := by
  have hp : 0 < product := by linarith only [product_bounds.1]
  rw [gamma, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith only [product_bounds.1,product_bounds.2,zeta_bounds.1,zeta_bounds.2]

def firstSix (x : ℝ) : ℕ := ⌊x * 10^6⌋₊

theorem prefixes :
    firstSix π = 3141592 ∧ firstSix (Real.exp 1) = 2718281 ∧
    firstSix phi = 1618033 ∧ firstSix gamma = 86994 := by
  have hp : 0 < phi := by linarith only [phi_bounds.1]
  have hg : 0 < gamma := by linarith only [gamma_bounds.1]
  refine ⟨?_,?_,?_,?_⟩ <;> unfold firstSix <;> rw [Nat.floor_eq_iff (by positivity)] <;>
    constructor <;> norm_num <;>
    linarith only [Real.pi_gt_d6,Real.pi_lt_d6,Real.exp_one_gt_d9,Real.exp_one_lt_d9,
      phi_bounds.1,phi_bounds.2,gamma_bounds.1,gamma_bounds.2]

end TriOctagon.Digits
