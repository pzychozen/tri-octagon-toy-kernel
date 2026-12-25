module

public import TriOctagon.Relaxation

/-! Quantitative capture after entrance. All terms use the actual PHASE
update. The radius comparison projects both neighbours onto the current
central site's direction. It needs no positivity of the complex coordinates. -/
@[expose] public section
noncomputable section
namespace TriOctagon.TailEstimate

open Native Bearings NPC Symmetry Filter Topology
open scoped Real

def β : ℝ := 8571/10000
def gap : ℝ := arcFactor^2 - β

theorem constants : 0 < β ∧ β < 1 ∧ 0 < arcFactor ∧ 0 < gap := by
  have h : 97/100 < arcFactor := by
    unfold arcFactor
    linarith [Shell.sqrt2_bounds.2]
  unfold gap β
  exact ⟨by norm_num, by norm_num, by linarith, by nlinarith⟩

theorem quarter : (1:ℝ)/4 ≤ π/12 := by
  have hh := Real.sin_le (by positivity : (0:ℝ) ≤ π/6)
  rw [Real.sin_pi_div_six] at hh
  linarith

/-- Start the nested intervals at the supplied width, which may be narrower
than the universal π/12 admission arc. -/
theorem arcs {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    (hw : b-a ≤ π/12) :
    ∃ t : ℝ, ∀ n : ℕ, ∃ u v : ℝ, Arc (phaseStep^[n] x) u v ∧ t ∈ Set.Icc u v ∧
      v-u ≤ arcFactor^n * (b-a) := by
  let valid (n : ℕ) (p : ℝ × ℝ) := Arc (phaseStep^[n] x) p.1 p.2 ∧ p.2-p.1 ≤ π/12
  have possible (n : ℕ) (p : ℝ × ℝ) : ∃ q : ℝ × ℝ, valid n p →
      valid (n+1) q ∧ p.1 ≤ q.1 ∧ q.2 ≤ p.2 ∧ q.2-q.1 ≤ arcFactor*(p.2-p.1) := by
    by_cases hp : valid n p
    · obtain ⟨u,v,hu,hv,hw',he⟩ := nested_arc (admissible_iterate hx n) hp.1 hp.2
      refine ⟨(u,v),fun _ => ⟨⟨?_,?_⟩,hu,hv,hw'⟩⟩
      · dsimp only
        rw [Function.iterate_succ_apply']
        exact he
      · dsimp only
        linarith [hp.2]
    · exact ⟨p,fun h => (hp h).elim⟩
  choose refineArc hstep using possible
  let p : ℕ → ℝ × ℝ := Nat.rec (motive:=fun _ => ℝ × ℝ) (a,b) refineArc
  have good (n : ℕ) : valid n (p n) := by
    induction n with
    | zero => exact ⟨ha,hw⟩
    | succ n ih => exact (hstep n _ ih).1
  have hs (n : ℕ) : (p n).1 ≤ (p (n+1)).1 ∧ (p (n+1)).2 ≤ (p n).2 ∧
      (p (n+1)).2 - (p (n+1)).1 ≤ arcFactor*((p n).2-(p n).1) := (hstep n _ (good n)).2
  have width (n : ℕ) : (p n).2 - (p n).1 ≤ arcFactor^n * (b-a) := by
    induction n with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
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
  exact ⟨t,fun n => ⟨_,_,(good n).1,Set.mem_iInter.mp ht n,width n⟩⟩

theorem projection_error {x : Tri} (hx : Admitted x) {a b u : ℝ} (ha : Arc x a b)
    (hu : u ∈ Set.Icc a b) (i : Site) :
    ‖x i‖ - (frame u (x i)).re ≤ 11/20*(b-a)^2 := by
  obtain ⟨v,⟨hl,hr⟩,hv⟩ := ha i
  have hm : (v-u)^2 ≤ (b-a)^2 := by
    rw [sq_le_sq,abs_of_nonneg (sub_nonneg.mpr (hl.trans hr))]
    exact abs_le.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have hc : 1 - (b-a)^2/2 ≤ Real.cos (v-u) :=
    le_trans (by linarith) Real.one_sub_sq_div_two_le_cos
  rw [frame_re hv]
  linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (x i)),
    mul_le_mul_of_nonneg_right (amplitude hx i).2 (sq_nonneg (b-a))]

theorem radial_loss {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b) :
    ‖radial (phaseStep x) - aligned (radial x)‖ ≤ 11/600*(b-a)^2 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨u,hu,he⟩ := ha i
  have hpr := projection_error hx ha hu
  have hl := Complex.re_le_norm (frame u (stage x i))
  rw [stage_re,frame_re he,sub_self,Real.cos_zero,mul_one] at hl
  rw [show ‖frame u (stage x i)‖ = ‖stage x i‖ by rw [frame,norm_mul,rotor_norm,one_mul]] at hl
  have hhi : ‖stage x i‖ ≤ aligned (radial x) i := by
    rw [stage_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (coeff_bounds i (amplitude hx i)).1,
      norm_div,show ‖(60:ℂ)‖ = 60 by norm_num]
    unfold aligned radial
    linarith [norm_add_le (x (i-1)) (x (i+1))]
  have hn : radial (phaseStep x) i = ‖stage x i‖ := norm_step _ _ _ _ _ _
  rw [Pi.sub_apply,hn,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hhi)]
  unfold aligned radial
  linarith [hpr (i-1),hpr (i+1)]

/-- The first argument bounds the initial amplitude error. The second
bounds the one-step forcing coefficient before geometric decay. -/
def envelope (B A : ℝ) (n : ℕ) := B * β^n + A * ((arcFactor^(2*n) - β^n) / gap)
def full (B A D : ℝ) (n : ℕ) := envelope B A n + (11/10)*D*arcFactor^n
def bound (n : ℕ) := (1/5)*β^n +
  (107701/12800000)*((arcFactor^(2*n)-β^n)/(arcFactor^2-β)) + (11/40)*arcFactor^n

theorem recurrence (B A : ℝ) (n : ℕ) :
    envelope B A (n+1) = β * envelope B A n + A * arcFactor^(2*n) := by
  have hg := constants.2.2.2.ne'
  unfold envelope
  rw [Nat.mul_succ,pow_add,pow_succ β]
  field_simp
  unfold gap
  ring

theorem radial_step {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    {r : Site → ℝ} (hr : profile r) :
    ‖radial (phaseStep x)-r‖ ≤ β * ‖radial x-r‖ + 11/600*(b-a)^2 := by
  have hc := aligned_contraction (x := radial x) (amplitude hx) hr.1
  rw [profile_fixed hr] at hc
  have ht := norm_add_le (radial (phaseStep x)-aligned (radial x)) (aligned (radial x)-r)
  rw [sub_add_sub_cancel] at ht
  unfold β
  exact ht.trans ((add_le_add (radial_loss hx ha) hc).trans_eq (add_comm _ _))

theorem radial_bound {x : Tri} (hx : Admitted x) {r : Site → ℝ} (hr : profile r)
    {B A D : ℝ} (hB : ‖radial x-r‖ ≤ B) (hA : 11/600*D^2 ≤ A)
    (hs : ∀ n : ℕ, ∃ u v, Arc (phaseStep^[n] x) u v ∧ v-u ≤ arcFactor^n * D)
    (n : ℕ) : ‖radial (phaseStep^[n] x) - r‖ ≤ envelope B A n := by
  induction n with
  | zero => simpa [envelope] using hB
  | succ n ih =>
    obtain ⟨u,v,ha,hw⟩ := hs n
    obtain ⟨_,⟨hl,hr'⟩,_⟩ := ha 0
    have h := pow_le_pow_left₀ (sub_nonneg.mpr (hl.trans hr')) hw 2
    have h₂ : 11/600*(v-u)^2 ≤ A*arcFactor^(2*n) := by
      refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 11/600)).trans ?_
      rw [mul_pow,pow_right_comm arcFactor n 2,← pow_mul]
      have hc := arc_factor_range.1
      exact (show 11/600 * (arcFactor^(2*n) * D^2) =
        11/600 * D^2 * arcFactor^(2*n) by ring).le.trans
        (mul_le_mul_of_nonneg_right hA (by positivity))
    rw [Function.iterate_succ_apply',recurrence]
    exact (radial_step (admissible_iterate hx n) ha hr).trans
      (add_le_add (mul_le_mul_of_nonneg_left ih constants.1.le) h₂)

theorem chord_bound {x : Tri} (hx : Admitted x) {u v t : ℝ} (ha : Arc x u v)
    (ht : t ∈ Set.Icc u v) (i : Site) :
    ‖x i - (‖x i‖:ℂ)*rotor t‖ ≤ 11/10*(v-u) := by
  obtain ⟨w,⟨hl,hr⟩,hw⟩ := ha i
  have hwt : |w-t| ≤ v-u := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hid : x i - (‖x i‖:ℂ)*rotor t = (‖x i‖:ℂ)*(rotor w - rotor t) := by
    rw [mul_sub,← show x i = _ from hw]
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact mul_le_mul (amplitude hx i).2 ((rotor_chord _ _).trans hwt) (norm_nonneg _) (by norm_num)

theorem compare_state {x : Tri} (hx : Admitted x) {u v t : ℝ} (ha : Arc x u v)
    (ht : t ∈ Set.Icc u v) (r : Site → ℝ) :
    ‖x-rotate (rotor t) (realState r)‖ ≤ ‖radial x-r‖ + 11/10*(v-u) := by
  have hn := sub_nonneg.mpr (ht.1.trans ht.2)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hm : ‖(‖x i‖:ℂ)*rotor t - rotor t * (r i:ℂ)‖ ≤ ‖radial x-r‖ := by
    rw [mul_comm (rotor t),← sub_mul,norm_mul,rotor_norm,mul_one,
      ← Complex.ofReal_sub,Complex.norm_real]
    exact norm_le_pi_norm (radial x-r) i
  have hh := norm_add_le ((‖x i‖:ℂ)*rotor t - rotor t * (r i:ℂ))
    (x i - (‖x i‖:ℂ)*rotor t)
  rw [add_comm,sub_add_sub_cancel] at hh
  exact hh.trans (add_le_add hm (chord_bound hx ha ht i))

theorem full_estimate {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    (hw : b-a ≤ π/12) {r : Site → ℝ} (hr : profile r) {B A D : ℝ}
    (hB : ‖radial x-r‖ ≤ B) (hA : 11/600*D^2 ≤ A) (hD : b-a ≤ D) :
    ∃ t : ℝ, ∀ n : ℕ, ‖phaseStep^[n] x - rotate (rotor t) (realState r)‖ ≤ full B A D n := by
  obtain ⟨t,ht⟩ := arcs hx ha hw
  have hwidth (n : ℕ) : arcFactor^n * (b-a) ≤ arcFactor^n * D :=
    mul_le_mul_of_nonneg_left hD (pow_nonneg arc_factor_range.1 n)
  have hs (n : ℕ) : ∃ u v, Arc (phaseStep^[n] x) u v ∧ v-u ≤ arcFactor^n * D := by
    obtain ⟨u,v,h,_,hh⟩ := ht n
    exact ⟨u,v,h,hh.trans (hwidth n)⟩
  refine ⟨t,fun n => ?_⟩
  obtain ⟨u,v,harc,hlim,hd⟩ := ht n
  refine (compare_state (admissible_iterate hx n) harc hlim r).trans
    (add_le_add (radial_bound hx hr hB hA hs n) ?_)
  rw [mul_assoc,mul_comm D]
  exact mul_le_mul_of_nonneg_left (hd.trans (hwidth n)) (by norm_num)

/-- The parent estimate for any width up to π/12, using the actual
initial discrepancy and the sharper neighbour-only quadratic constant. -/
theorem inherited {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    (hw : b-a ≤ π/12) {r : Site → ℝ} (hr : profile r) :
    ∃ t : ℝ, ∀ n : ℕ, ‖phaseStep^[n] x - rotate (rotor t) (realState r)‖ ≤
      full ‖radial x-r‖ (11/600*(b-a)^2) (b-a) n :=
  full_estimate hx ha hw hr le_rfl le_rfl le_rfl

theorem initial_error {x : Tri} (hx : Admitted x) {r : Site → ℝ} (hr : profile r) :
    ‖radial x-r‖ ≤ 1/5 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs,radial,abs_le]
  constructor <;> linarith [(amplitude hx i).1,(amplitude hx i).2,(hr.1 i).1,(hr.1 i).2]

theorem bound_eq : bound = full (1/5) (107701/12800000) (1/4) := by
  funext n
  unfold bound full envelope gap
  ring

theorem tail {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    (hw : b-a ≤ 1/4) {r : Site → ℝ} (hr : profile r) :
    ∃ t : ℝ, ∀ j : ℕ, ‖phaseStep^[j] x - rotate (rotor t) (realState r)‖ ≤ bound j := by
  rw [bound_eq]
  exact full_estimate hx ha (hw.trans quarter) hr (initial_error hx hr) (by norm_num) hw

theorem full_limit (B A D : ℝ) : Tendsto (full B A D) atTop (𝓝 0) := by
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one arc_factor_range.1 arc_factor_range.2
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one constants.1.le constants.2.1
  have hh : Tendsto (fun n : ℕ => arcFactor^(2*n)) atTop (𝓝 0) := by
    simpa only [two_mul,pow_add,mul_zero] using hc.mul hc
  have h := ((hb.const_mul B).add (((hh.sub hb).div_const gap).const_mul A)).add
    (hc.const_mul (11/10*D))
  unfold full envelope
  simpa using h

theorem bound_limit : Tendsto bound atTop (𝓝 0) := by
  rw [bound_eq]
  exact full_limit _ _ _

theorem convergence {x : Tri} (hx : Admitted x) {a b : ℝ} (ha : Arc x a b)
    (hw : b-a ≤ 1/4) {r : Site → ℝ} (hr : profile r) :
    ∃ t : ℝ, (∀ j : ℕ, ‖phaseStep^[j] x - rotate (rotor t) (realState r)‖ ≤ bound j) ∧
      Tendsto (fun j : ℕ => phaseStep^[j] x) atTop (𝓝 (rotate (rotor t) (realState r))) := by
  obtain ⟨t,ht⟩ := tail hx ha hw hr
  refine ⟨t,ht,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound_limit
    (fun _ => norm_nonneg _) ht

end TriOctagon.TailEstimate
