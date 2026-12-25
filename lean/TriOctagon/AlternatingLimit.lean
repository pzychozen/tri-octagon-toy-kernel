module

public import TriOctagon.Alternating
public import TriOctagon.Magnetic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-! From summably fast return in the positive gauge to convergence to
one common rotation. Unit complex phases avoid choices of angle lifts. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Alternating
open Native Symmetry Readouts Filter Topology
open scoped ComplexConjugate
variable {p : Model} {x : Tri} {c : ℂ}

private theorem diff_direction {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (fun a : ℂ => Real.sin a.arg) z ∧
    DifferentiableAt ℝ (fun a : ℂ => Real.cos a.arg) z := by
  have hn : DifferentiableAt ℝ (fun a : ℂ => ‖a‖) z := differentiableAt_id.norm ℝ hz
  have hs : DifferentiableAt ℝ (fun a : ℂ => a.im / ‖a‖) z :=
    by simp only [div_eq_mul_inv]; exact Complex.imCLM.differentiableAt.mul (hn.inv (norm_ne_zero_iff.mpr hz))
  have hc : DifferentiableAt ℝ (fun a : ℂ => a.re / ‖a‖) z :=
    by simp only [div_eq_mul_inv]; exact Complex.reCLM.differentiableAt.mul (hn.inv (norm_ne_zero_iff.mpr hz))
  refine ⟨by simpa only [Complex.sin_arg] using hs, hc.congr_of_eventuallyEq ?_⟩
  filter_upwards [continuousAt_id.eventually_ne hz] with a ha
  exact Complex.cos_arg ha

private theorem diff_pair {a b : Tri → ℂ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hna : a x ≠ 0) (hnb : b x ≠ 0) :
    DifferentiableAt ℝ (fun y => pair (a y) (b y)) x := by
  obtain ⟨sa,ca⟩ := diff_direction hna
  obtain ⟨sb,cb⟩ := diff_direction hnb
  have hs : DifferentiableAt ℝ (fun y => Real.sin ((b y).arg - (a y).arg)) x := by
    simp only [Real.sin_sub]
    exact ((sb.comp x hb).mul (ca.comp x ha)).sub ((cb.comp x hb).mul (sa.comp x ha))
  simp only [pair, Real.sin_three_mul]
  exact (differentiableAt_const _).mul hs |>.sub ((differentiableAt_const _).mul (hs.pow 3))

theorem F_diff (h : regular p x) : DifferentiableAt ℝ (F p) x := by
  have hd (i) : DifferentiableAt ℝ (fun y => pre p.ε p.g p.k y i) x := by
    unfold pre lap
    have hn : DifferentiableAt ℝ (fun y : Tri => ((‖y i‖:ℂ)^2)) x := by
      simp only [← Complex.ofReal_pow]
      exact Complex.ofRealCLM.differentiableAt.comp x ((differentiableAt_apply i x).norm_sq ℝ)
    fun_prop (disch := assumption)
  rw [differentiableAt_pi]
  intro i
  have hp (j) := diff_pair (hd i) (hd j) (h i) (h j)
  have hk : DifferentiableAt ℝ (fun y => kick p.l (pre p.ε p.g p.k y) i) x :=
    (differentiableAt_const _).mul ((hp (i-1)).add (hp (i+1)))
  exact (hd i).mul (((Complex.ofRealCLM.differentiableAt.comp x hk).mul
    (differentiableAt_const Complex.I)).cexp)

theorem phase_diff (h : anchor p x ≠ 0) : DifferentiableAt ℝ (phase p) x := by
  have ha : DifferentiableAt ℝ (anchor p) x := by unfold anchor; fun_prop
  unfold phase
  simp only [div_eq_mul_inv]
  exact ha.mul ((Complex.ofRealCLM.differentiableAt.comp x (ha.norm ℝ h)).inv (by
    change (‖anchor p x‖ : ℂ) ≠ 0
    simp [h]))

theorem anchor_rotate (c : ℂ) (p : Model) (x : Tri) :
    anchor p (rotate c x) = c * anchor p x := by
  rw [anchor,anchor,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [rotate]; ring

theorem phase_rotate (hc : ‖c‖ = 1) (p : Model) (x : Tri) :
    phase p (rotate c x) = c * phase p x := by
  rw [phase,phase,anchor_rotate,norm_mul,hc,one_mul,mul_div_assoc]

theorem gauge_rotate (hc : ‖c‖ = 1) (p : Model) (x : Tri) :
    gauge p (rotate c x) = gauge p x := by
  funext i
  simp only [gauge,rotate,phase_rotate hc,map_mul]
  linear_combination conj (phase p x) * x i * mul_conj hc

theorem increment (he : Exchanged p x) :
    DifferentiableAt ℝ (fun y => phase p (F p (F p y))) x ∧ phase p (F p (F p x)) = 1 := by
  obtain ⟨r,hr,hr'⟩ := he.slice
  constructor
  · have h : anchor p (F p (F p x)) ≠ 0 := by rw [he.primitive.1,hr']; positivity
    exact (phase_diff h).comp x ((F_diff he.other_regular).comp x (F_diff he.live))
  · rw [he.primitive.1,phase,hr',Complex.norm_real,Real.norm_of_nonneg hr.le,
      div_self (by positivity)]

theorem constant_phase (he : Exchanged p x) (y : ℕ → Tri)
    (hy : ∀ n, y (n+1) = F p (F p (y n))) (ha : ∀ n, anchor p (y n) ≠ 0)
    (hr : ∀ n, regular p (gauge p (y n)) ∧ regular p (F p (gauge p (y n))))
    (hs : Summable (fun n => ‖gauge p (y n) - x‖)) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ Tendsto y atTop (𝓝 (rotate b x)) ∧
      Tendsto (fun n => F p (y n)) atTop (𝓝 (rotate b (F p x))) := by
  let z (n : ℕ) := gauge p (y n)
  let a (n : ℕ) := phase p (y n)
  let d (v : Tri) := phase p (F p (F p v))
  have hu (n : ℕ) : ‖a n‖ = 1 := phase_unit (ha n)
  have hrec (n : ℕ) : y n = rotate (a n) (z n) := (unframe (ha n)).symm
  have hp (n : ℕ) : a (n+1) = a n * d (z n) := by
    change phase p (y (n+1)) = _
    rw [hy,hrec n,F_rotate (hr n).1 (hu n),F_rotate (hr n).2 (hu n),phase_rotate (hu n)]
  have ht : Tendsto z atTop (𝓝 x) := tendsto_iff_norm_sub_tendsto_zero.mpr hs.tendsto_atTop_zero
  have hd : Summable (fun n => ‖d (z n) - d x‖) :=
    summable_of_isBigO_nat hs ((increment he).1.isBigO_sub.norm_norm.comp_tendsto ht)
  have hc : CauchySeq a := by
    apply cauchySeq_of_dist_le_of_summable _ _ hd
    intro n
    rw [dist_comm,dist_eq_norm,hp,show d x = 1 from (increment he).2,
      ← mul_sub_one, norm_mul, hu, one_mul]
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b,tendsto_nhds_unique hb.norm (by simp only [hu]; exact tendsto_const_nhds),?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    exact (hb.mul (tendsto_pi_nhds.mp ht i)).congr' (Eventually.of_forall fun n =>
      congrFun (hrec n).symm i)
  · have hf := (F_diff he.live).continuousAt.tendsto.comp ht
    apply tendsto_pi_nhds.mpr
    intro i
    refine (hb.mul (tendsto_pi_nhds.mp hf i)).congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    rw [hrec n,F_rotate (hr n).1 (hu n)]
    rfl

/-- For a positive slice realization of a trapping box, δ can be the
weighted sup distance to x in five quotient coordinates. -/
structure Trap (p : Model) (x : Tri) (U : Set Tri) (δ : Tri → ℝ) (K q : ℝ) : Prop where
  cycle : Exchanged p x
  member : x ∈ U
  regular₁ : ∀ y ∈ U, regular p y
  regular₂ : ∀ y ∈ U, regular p (F p y)
  chart₁ : ∀ y ∈ U, anchor p (F p y) ≠ 0
  chart₂ : ∀ y ∈ U, anchor p (F p (F p y)) ≠ 0
  returns : ∀ y ∈ U, quotient p (quotient p y) ∈ U
  bound : ∀ y ∈ U, ‖y - x‖ ≤ K * δ y
  Kpos : 0 ≤ K
  contract : ∀ y ∈ U, δ (quotient p (quotient p y)) ≤ q * δ y
  rate : 0 ≤ q ∧ q < 1

variable {U : Set Tri} {δ : Tri → ℝ} {K q : ℝ}

theorem Trap.advance (h : Trap p x U δ K q) {y : Tri}
    (hy : anchor p y ≠ 0) (hz : gauge p y ∈ U) :
    anchor p (F p (F p y)) ≠ 0 ∧
    gauge p (F p (F p y)) = quotient p (quotient p (gauge p y)) := by
  let z := gauge p y
  have ha := phase_unit hy
  have hb := phase_unit (h.chart₁ z hz)
  have hc : ‖conj (phase p (F p z))‖ = 1 := by simpa
  have hf : F p (F p y) = rotate (phase p y) (F p (F p z)) := by
    calc
      F p (F p y) = F p (F p (rotate (phase p y) z)) := by rw [unframe hy]
      _ = _ := by rw [F_rotate (h.regular₁ z hz) ha,F_rotate (h.regular₂ z hz) ha]
  rw [hf,anchor_rotate,gauge_rotate ha]
  refine ⟨mul_ne_zero (norm_ne_zero_iff.mp (by rw [ha]; norm_num)) (h.chart₂ z hz),?_⟩
  change _ = gauge p (F p (rotate (conj (phase p (F p z))) (F p z)))
  rw [F_rotate (h.regular₂ z hz) hc,gauge_rotate hc]

theorem Trap.limit (h : Trap p x U δ K q) {y : ℕ → Tri}
    (hy : ∀ n, y (n+1) = F p (F p (y n)))
    (ha : anchor p (y 0) ≠ 0) (hz : gauge p (y 0) ∈ U) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ Tendsto y atTop (𝓝 (rotate b x)) ∧
      Tendsto (fun n => F p (y n)) atTop (𝓝 (rotate b (F p x))) := by
  have hs (n : ℕ) : anchor p (y n) ≠ 0 ∧ gauge p (y n) ∈ U ∧
      δ (gauge p (y n)) ≤ q^n*δ (gauge p (y 0)) := by
    induction n with
    | zero => exact ⟨ha,hz,by simp⟩
    | succ n ih =>
      obtain ⟨hb,hv⟩ := h.advance ih.1 ih.2.1
      rw [hy,hv,pow_succ',mul_assoc]
      exact ⟨hb,h.returns _ ih.2.1,
        (h.contract _ ih.2.1).trans (mul_le_mul_of_nonneg_left ih.2.2 h.rate.1)⟩
  apply constant_phase h.cycle y hy (fun n => (hs n).1)
    (fun n => ⟨h.regular₁ _ (hs n).2.1,h.regular₂ _ (hs n).2.1⟩)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => (h.bound _ (hs n).2.1).trans (mul_le_mul_of_nonneg_left (hs n).2.2 h.Kpos))
    (((summable_geometric_of_lt_one h.rate.1 h.rate.2).mul_right (δ (gauge p (y 0)))).mul_left K)

theorem Trap.at_entry (h : Trap p x U δ K q) {w : Tri} {N : ℕ}
    (ha : anchor p ((F p)^[N] w) ≠ 0) (hz : gauge p ((F p)^[N] w) ∈ U) :
    ∃ b : ℂ, ‖b‖ = 1 ∧
      Tendsto (fun n : ℕ => (F p)^[N+2*n] w) atTop (𝓝 (rotate b x)) ∧
      Tendsto (fun n : ℕ => (F p)^[N+1+2*n] w) atTop (𝓝 (rotate b (F p x))) := by
  have hy (n : ℕ) : (F p)^[N+2*(n+1)] w = F p (F p ((F p)^[N+2*n] w)) := by
    rw [show N+2*(n+1) = N+2*n + 1 + 1 by omega,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  have he : (fun n : ℕ => (F p)^[N+1+2*n] w) =
      (fun n : ℕ => F p ((F p)^[N+2*n] w)) := by
    funext n
    rw [show N+1+2*n = N+2*n + 1 by omega,Function.iterate_succ_apply']
  rw [he]
  exact h.limit (y := fun n => (F p)^[N+2*n] w) hy ha hz

/-- Exact normalization and step index used in G. The box entry and
its dynamical estimates remain explicit certificate inputs. -/
theorem repaired {u : Wells 3} {m : ℝ}
    (h : Trap (paper u m (1/200)) x U δ K (4789/5000))
    (ha : anchor (paper u m (1/200)) ((F (paper u m (1/200)))^[301] Magnetic.input) ≠ 0)
    (hz : gauge (paper u m (1/200)) ((F (paper u m (1/200)))^[301] Magnetic.input) ∈ U) :
    let f := F (paper u m (1/200))
    intensity Magnetic.input = 3 ∧ ∃ b : ℂ, ‖b‖ = 1 ∧
      Tendsto (fun n : ℕ => f^[301+2*n] Magnetic.input) atTop (𝓝 (rotate b x)) ∧
      Tendsto (fun n : ℕ => f^[302+2*n] Magnetic.input) atTop (𝓝 (rotate b (f x))) :=
  ⟨Magnetic.silent.2.2,h.at_entry ha hz⟩

theorem reflected (p : Model) (w : Tri) (N : ℕ) {y : Tri}
    (ht : Tendsto (fun n : ℕ => (F p)^[N+2*n] w) atTop (𝓝 y)) :
    Tendsto (fun n : ℕ => (F p)^[N+2*n] (mirror w)) atTop (𝓝 (mirror y)) := by
  have hm (n : ℕ) : (F p)^[n] (mirror w) = mirror ((F p)^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,F_mirror,Function.iterate_succ_apply']
  simp only [hm]
  exact (show Continuous mirror by unfold mirror; fun_prop).continuousAt.tendsto.comp ht

end TriOctagon.Alternating
