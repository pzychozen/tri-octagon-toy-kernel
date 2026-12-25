module

public import TriOctagon.Arc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A single limiting bearing for the admitted, fully evolving triad. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bearings
open Native Symmetry Filter Topology
open scoped Real

def arcFactor : ℝ := 1 - 3*Real.sqrt 2/200

theorem arc_factor_range : 0 ≤ arcFactor ∧ arcFactor < 1 := by
  unfold arcFactor
  constructor <;> linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]

theorem admissible_iterate {x : Tri} (hx : Admitted x) (n : ℕ) :
    Admitted (phaseStep^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact phase_invariant ih

/-- Simultaneous real lifts relative to a common limit, with the bound
valid for every time including the initial state and every site. -/
theorem bearing_arc {x : Tri} (hx : Admitted x) :
    ∃ t : ℝ, ∀ n : ℕ, ∀ i : ZMod 3, ∃ u : ℝ,
      Lifted ((phaseStep^[n] x) i) u ∧ |u-t| ≤ arcFactor^n * (π/12) := by
  obtain ⟨a,ha⟩ := admitted_arc hx
  let valid (n : ℕ) (p : ℝ × ℝ) := Arc (phaseStep^[n] x) p.1 p.2 ∧ p.2-p.1 ≤ π/12
  have possible (n : ℕ) (p : ℝ × ℝ) : ∃ q : ℝ × ℝ, valid n p →
      valid (n+1) q ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ q.2-q.1 ≤ arcFactor*(p.2-p.1) := by
    by_cases hp : valid n p
    · obtain ⟨u,v,hu,hv,hw,he⟩ := nested_arc (admissible_iterate hx n) hp.1 hp.2
      refine ⟨(u,v),fun _ => ⟨⟨?_,?_⟩,hu,hv,hw⟩⟩
      · dsimp only
        rw [Function.iterate_succ_apply']
        exact he
      · dsimp only
        linarith [hp.2]
    · exact ⟨p,fun h => (hp h).elim⟩
  choose refineArc hstep using possible
  let p : ℕ → ℝ × ℝ := Nat.rec (motive:=fun _ => ℝ × ℝ) (a,a+π/12) refineArc
  have good (n : ℕ) : valid n (p n) := by
    induction n with
    | zero => exact ⟨ha,show a+π/12-a ≤ π/12 by linarith⟩
    | succ n ih => exact (hstep n _ ih).1
  have hs (n : ℕ) : (p n).1 ≤ (p (n+1)).1 ∧ (p (n+1)).2 ≤ (p n).2 ∧
      (p (n+1)).2 - (p (n+1)).1 ≤ arcFactor*((p n).2-(p n).1) := (hstep n _ (good n)).2
  have width (n : ℕ) : (p n).2 - (p n).1 ≤ arcFactor^n * (π/12) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using (good 0).2
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (hs n).2.2.trans (mul_le_mul_of_nonneg_left ih arc_factor_range.1)
  let bands (n : ℕ) := Set.Icc (p n).1 (p n).2
  have hne (n : ℕ) : (bands n).Nonempty := by
    obtain ⟨u,hu,_⟩ := (good n).1 0
    exact ⟨u,hu⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    bands (fun n => Set.Icc_subset_Icc (hs n).1 (hs n).2.1) hne isCompact_Icc
    (fun _ => isClosed_Icc)
  refine ⟨t,fun n i => ?_⟩
  obtain ⟨u,⟨hl,hr⟩,hu⟩ := (good n).1 i
  obtain ⟨htl,htr⟩ := Set.mem_iInter.mp ht n
  exact ⟨u,hu,abs_le.mpr ⟨by linarith [width n], by linarith [width n]⟩⟩

theorem rotor_chord (u t : ℝ) : ‖rotor u - rotor t‖ ≤ |u-t| := by
  rw [show rotor u - rotor t = (rotor (u-t)-1)*rotor t by
    rw [sub_mul,← rotor_add,sub_add_cancel,one_mul],
    norm_mul,rotor_norm,mul_one,rotor,mul_comm _ Complex.I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem bearing_estimate {x : Tri} (hx : Admitted x) :
    ∃ t : ℝ, ∀ n : ℕ, ∀ i : ZMod 3,
      ‖(phaseStep^[n] x) i - (‖(phaseStep^[n] x) i‖:ℂ)*rotor t‖ ≤
        (11/10)*(arcFactor^n * (π/12)) := by
  obtain ⟨t,ht⟩ := bearing_arc hx
  refine ⟨t,fun n i => ?_⟩
  obtain ⟨u,hu,hw⟩ := ht n i
  have hid {w : ℂ} (hl : Lifted w u) :
      w - (‖w‖:ℂ)*rotor t = (‖w‖:ℂ)*(rotor u - rotor t) := by
    rw [mul_sub,← show w = _ from hl]
  rw [hid hu,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (amplitude (admissible_iterate hx n) i).2
    ((rotor_chord _ _).trans hw) (norm_nonneg _) (by norm_num)

theorem bearing_limit {x : Tri} (hx : Admitted x) :
    ∃ t : ℝ, ∀ i : ZMod 3, Tendsto
      (fun n : ℕ => (phaseStep^[n] x) i - (‖(phaseStep^[n] x) i‖:ℂ)*rotor t) atTop (𝓝 0) := by
  obtain ⟨t,ht⟩ := bearing_estimate hx
  refine ⟨t,fun i => ?_⟩
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one arc_factor_range.1 arc_factor_range.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => (11/10)*(arcFactor^n*(π/12))) atTop (𝓝 0) by
      simpa using (hg.mul_const (π/12)).const_mul (11/10))
    (fun _ => norm_nonneg _) (fun n => ht n i)

end TriOctagon.Bearings
