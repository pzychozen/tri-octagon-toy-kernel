module

public import TriOctagon.Native
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Paper A §7.2. Exact nonlinear behavior at the neutral zero-well branch. -/
@[expose] public section
noncomputable section
namespace TriOctagon.NeutralDecay
open Filter Topology Native

variable {m : ℕ} {ε : ℝ}

def branch (ε : ℝ) (x : State m) := Native.step ε 0 0 0 x

theorem branch_apply (x : State m) (i : ZMod m) :
    branch ε x i = ((1-ε*‖x i‖^2 : ℝ):ℂ) * x i := by
  simp [branch,Native.step,sync,pre,kick]
  ring

theorem origin (ε : ℝ) : branch ε (0 : State m) = 0 := by
  funext i
  simp [branch_apply]

/-- The full real derivative is the identity, including every transverse direction. -/
theorem derivative [NeZero m] (ε : ℝ) :
    HasFDerivAt (branch ε : State m → State m) (ContinuousLinearMap.id ℝ _) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  have he : Continuous (fun x : State m => |ε| * ‖x‖^2) := by fun_prop
  filter_upwards [he.continuousAt.eventually_lt continuousAt_const
    (show |ε| * ‖(0 : State m)‖^2 < c by simpa)] with x hx
  simp only [zero_add,origin,sub_zero,ContinuousLinearMap.id_apply]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply,branch_apply,Complex.ofReal_sub,Complex.ofReal_one,
    sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖x i‖)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_pi_norm x i) 2) (abs_nonneg ε)).trans hx.le) (norm_le_pi_norm x i)
    (norm_nonneg _) hc.le

def radius (ε : ℝ) (x : State m) (i : ZMod m) (n : ℕ) := ‖(branch ε)^[n] x i‖

theorem recurrence (x : State m) (i : ZMod m) (n : ℕ) :
    radius ε x i (n+1) = |1-ε*radius ε x i n ^ 2| * radius ε x i n := by
  unfold radius
  rw [Function.iterate_succ_apply',branch_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]

variable {x : State m} {i : ZMod m}

theorem trapped (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) (n : ℕ) :
    0 < radius ε x i n ∧ ε * radius ε x i n ^ 2 < 1 := by
  induction n with
  | zero => exact ⟨norm_pos_iff.mpr hx,hs⟩
  | succ n ih =>
    obtain ⟨hp,hlt⟩ := ih
    have ht := sub_pos.mpr hlt
    rw [recurrence,abs_of_pos ht]
    refine ⟨mul_pos ht hp,?_⟩
    have h₁ : 1-ε*radius ε x i n ^ 2 ≤ 1 := sub_le_self _ (by positivity)
    have h₂ := mul_le_of_le_one_left hp.le h₁
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos ht hp).le h₂ 2) hε.le) hlt

theorem falls (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) (n : ℕ) :
    radius ε x i (n+1) < radius ε x i n := by
  obtain ⟨hp,ht⟩ := trapped hε hx hs n
  rw [recurrence,abs_of_pos (sub_pos.mpr ht)]
  exact mul_lt_of_lt_one_left hp (sub_lt_self _ (by positivity))

theorem vanish (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) :
    Tendsto (radius ε x i) atTop (𝓝 0) := by
  let r := radius ε x i
  let a := ⨅ n, r n
  have ha : Tendsto r atTop (𝓝 a) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (falls hε hx hs n).le)
      ⟨0,by rintro _ ⟨n,rfl⟩; exact (trapped hε hx hs n).1.le⟩
  have he : Tendsto (fun n => r (n+1)) atTop (𝓝 ((1-ε*a^2)*a)) := by
    have hc : Continuous (fun u : ℝ => (1-ε*u^2)*u) := by fun_prop
    apply (hc.continuousAt.tendsto.comp ha).congr'
    filter_upwards with n
    exact (show radius ε x i (n+1) = (1-ε*r n^2)*r n by
      rw [recurrence,abs_of_pos (sub_pos.mpr (trapped hε hx hs n).2)]).symm
  have hf := tendsto_nhds_unique ha ((tendsto_add_atTop_iff_nat 1).mp he)
  have hz : ε * a^3 = 0 := by linarith
  have h₀ := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left hε.ne')
  rwa [h₀] at ha

theorem inverse_increment (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) (n : ℕ) :
    (radius ε x i (n+1) ^ 2)⁻¹ - (radius ε x i n ^ 2)⁻¹ =
      ε*(2-ε*radius ε x i n ^ 2)/(1-ε*radius ε x i n ^ 2)^2 := by
  obtain ⟨hp,ht⟩ := trapped hε hx hs n
  have hd := sub_pos.mpr ht
  rw [recurrence,abs_of_pos hd]
  field_simp
  ring

theorem scaled_inverse (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (radius ε x i n ^ 2)⁻¹) atTop (𝓝 (2*ε)) := by
  let f := fun n => (radius ε x i n ^ 2)⁻¹
  have hc : ContinuousAt (fun r : ℝ => ε*(2-ε*r^2)/(1-ε*r^2)^2) 0 := by
    apply ContinuousAt.div <;> first | fun_prop | norm_num
  have ht : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 (2*ε)) := by
    have ht' := hc.tendsto.comp (vanish hε hx hs)
    simp only [Function.comp_def,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,one_pow,
      div_one,mul_comm ε (2:ℝ)] at ht'
    exact ht'.congr' (Eventually.of_forall fun n => (inverse_increment hε hx hs n).symm)
  have hu := ht.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (f 0))
  rw [add_zero] at hu
  apply hu.congr'
  filter_upwards with n
  simp only [Finset.sum_range_sub]
  unfold f
  ring

/-- Precise algebraic asymptotic for each initially nonzero small channel. -/
theorem algebraic_rate (hε : 0 < ε) (hx : x i ≠ 0) (hs : ε*‖x i‖^2 < 1) :
    Tendsto (fun n : ℕ => Real.sqrt (2*ε*n) * radius ε x i n) atTop (𝓝 1) := by
  have hn : 2*ε ≠ 0 := by positivity
  have ht := ((tendsto_const_nhds (x := 2*ε)).div (scaled_inverse hε hx hs) hn).sqrt
  rw [div_self hn,Real.sqrt_one] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [show 2*ε*(radius ε x i n^2 * (n:ℝ)) = 2*ε*n * radius ε x i n^2 by ring,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (trapped hε hx hs n).1.le]

/-- All sufficiently small inputs converge, including those with zero sites. -/
theorem attraction [NeZero m] (hε : 0 < ε) (hs : ∀ j, ε*‖x j‖^2 < 1) :
    Tendsto (fun n : ℕ => (branch ε)^[n] x) atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro j
  by_cases hj : x j = 0
  · have hz (n : ℕ) : (branch ε)^[n] x j = 0 := by
      induction n with
      | zero => exact hj
      | succ n ih => rw [Function.iterate_succ_apply',branch_apply,ih,mul_zero]
    simp [hz]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (vanish hε hj (hs j))

end TriOctagon.NeutralDecay
