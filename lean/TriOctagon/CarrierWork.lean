module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open MeasureTheory Set Real
open scoped RealInnerProductSpace

namespace TriOctagon.CarrierWork

/-! Signed work of the conditional C1 carrier. The native update is not a premise.
The two partial derivatives in local_balance are evaluated at the same point. -/

def density (p r : ℝ) := (p^2+r^2)/2
def flux (c p r : ℝ) := c*p*r

theorem local_balance {p r : ℝ → ℝ → ℝ} {c t s pt rt ps rs g : ℝ}
    (hp : HasDerivAt (fun v => p v s) pt t) (hr : HasDerivAt (fun v => r v s) rt t)
    (hq : HasDerivAt (p t) ps s) (hu : HasDerivAt (r t) rs s)
    (h₁ : pt + c*rs = g) (h₂ : rt + c*ps = 0) :
    deriv (fun v => density (p v s) (r v s)) t +
    deriv (fun u => flux c (p t u) (r t u)) s = p t s * g := by
  rw [show deriv (fun v => density (p v s) (r v s)) t = _ from
      (((hp.pow 2).add (hr.pow 2)).div_const 2).deriv,
    show deriv (fun u => flux c (p t u) (r t u)) s = _ from
      ((hq.const_mul c).mul hu).deriv]
  norm_num
  linear_combination p t s * h₁ + r t s * h₂

theorem periodic_parts {p r ps rs : ℝ → ℝ} {L : ℝ}
    (hp : ∀ s ∈ uIcc 0 L, HasDerivAt p (ps s) s)
    (hr : ∀ s ∈ uIcc 0 L, HasDerivAt r (rs s) s)
    (h₁ : IntervalIntegrable (fun s => p s * rs s) volume 0 L)
    (h₂ : IntervalIntegrable (fun s => r s * ps s) volume 0 L)
    (pp : p L = p 0) (pr : r L = r 0) :
    (∫ s in (0:ℝ)..L, p s * rs s) + (∫ s in (0:ℝ)..L, r s * ps s) = 0 := by
  rw [← intervalIntegral.integral_add h₁ h₂,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => p s * r s) _ (h₁.add h₂)]
  · simp [pp,pr]
  · intro s hs
    convert (hp s hs).mul (hr s hs) using 1
    ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def energy (p r : ℝ → H) (t : ℝ) := (‖p t‖ ^ 2 + ‖r t‖ ^ 2)/2

def source (a b : H) (u v : ℝ → ℝ) (t : ℝ) := (u t) • a + (v t) • b

def work (p : ℝ → H) (a b : H) (u v : ℝ → ℝ) (t : ℝ) :=
  u t * ⟪a,p t⟫ + v t * ⟪b,p t⟫

def drive (u v : ℝ → ℝ) (t : ℝ) := √((u t)^2+(v t)^2)

/-- The spatial derivatives are strong L² data. Periodic integration by parts
is the only spatial condition needed for the global estimate. -/
structure Evolution (p r : ℝ → H) (a b : H) (u v : ℝ → ℝ) (c t : ℝ) : Prop where
  law : ∃ ps rs : H, HasDerivAt p (source a b u v t - c • rs) t ∧
    HasDerivAt r (-(c • ps)) t ∧ ⟪p t,rs⟫ + ⟪r t,ps⟫ = 0

structure Profiles (a b : H) (ε : ℝ) : Prop where
  positive : 0 < ε
  left : ‖a‖^2 = 2/(3*ε)
  right : ‖b‖^2 = 2/(3*ε)
  disjoint : ⟪a,b⟫ = 0

variable {p r : ℝ → H} {a b : H} {u v : ℝ → ℝ} {c t ε : ℝ}

theorem work_eq (p : ℝ → H) (a b : H) (u v : ℝ → ℝ) (t : ℝ) :
    work p a b u v t = ⟪p t,source a b u v t⟫ := by
  simp only [work,source,inner_add_right,real_inner_smul_right,
    real_inner_comm (p t) a, real_inner_comm (p t) b]

theorem signed_work (h : Evolution p r a b u v c t) :
    HasDerivAt (energy p r) (work p a b u v t) t := by
  obtain ⟨ps,rs,hp,hr,hs⟩ := h.law
  rw [work_eq,show ⟪p t,source a b u v t⟫ =
      (2 * ⟪p t,source a b u v t - c • rs⟫ + 2 * ⟪r t,-(c • ps)⟫) / 2 by
    rw [inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_smul_right]
    linear_combination c*hs]
  exact (hp.norm_sq.add hr.norm_sq).div_const 2

theorem source_sq (h : Profiles a b ε) (u v : ℝ → ℝ) (t : ℝ) :
    ‖source a b u v t‖^2 = 2/(3*ε) * drive u v t ^ 2 := by
  rw [source,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h.disjoint,
      norm_smul,norm_smul,mul_pow,mul_pow,h.left,h.right,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,drive,Real.sq_sqrt (by positivity)]
  ring

omit [InnerProductSpace ℝ H] in
theorem energy_nonneg (p r : ℝ → H) (t : ℝ) : 0 ≤ energy p r t := by
  unfold energy
  positivity

theorem work_bound (h : Profiles a b ε) (p r : ℝ → H) (u v : ℝ → ℝ) (t : ℝ) :
    work p a b u v t ≤ 2 * √(energy p r t) * (1 / √(3*ε) * drive u v t) := by
  have he := h.positive
  have hd : 0 ≤ drive u v t := Real.sqrt_nonneg _
  have hE := energy_nonneg p r t
  rw [work_eq]
  refine le_trans (real_inner_le_norm _ _) (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,source_sq h,mul_pow,mul_pow,Real.sq_sqrt hE,mul_pow,div_pow,
    Real.sq_sqrt (by positivity),energy]
  field_simp
  nlinarith [sq_nonneg (‖r t‖ * drive u v t)]

private theorem integrable {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    IntervalIntegrable f volume 0 t :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht])

/-- Regularization by δ² avoids differentiating the square root at zero. -/
theorem sqrt_estimate {E W B : ℝ → ℝ} (ht : 0 ≤ t)
    (hE : ContinuousOn E (Icc 0 t)) (hW : ContinuousOn W (Icc 0 t))
    (hB : ContinuousOn B (Icc 0 t))
    (hd : ∀ x ∈ Ioo 0 t, HasDerivAt E (W x) x)
    (he : ∀ x, 0 ≤ E x) (hb : ∀ x, 0 ≤ B x)
    (hw : ∀ x, W x ≤ 2 * √(E x) * B x) :
    √(E t) ≤ √(E 0) + ∫ x in (0:ℝ)..t, B x := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hp (x : ℝ) : 0 < E x + δ^2 := add_pos_of_nonneg_of_pos (he _) (by positivity)
  let S (x : ℝ) := √(E x + δ^2)
  have hs : ContinuousOn S (Icc 0 t) := (hE.add continuousOn_const).sqrt
  have hs' (x : ℝ) : 0 < 2 * S x := mul_pos (by norm_num) (Real.sqrt_pos.2 (hp _))
  have hm (x : ℝ) : √(E x) ≤ S x := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
  let D (x : ℝ) := W x / (2 * S x)
  have hD : IntervalIntegrable D volume 0 t :=
    integrable ht (hW.div (hs.const_mul 2) (fun x _ => (hs' x).ne'))
  have h₁ := intervalIntegral.integral_mono_on ht hD (integrable ht hB) (by
    intro x _
    apply (div_le_iff₀ (hs' x)).2
    rw [mul_comm (B x)]
    exact le_trans (hw x) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm x) (by norm_num)) (hb x)))
  have h₂ : (∫ x in (0:ℝ)..t, D x) = S t - S 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hs
      (fun x hx => ((hd x hx).add_const (δ^2)).sqrt (hp x).ne') hD
  have h₃ : S 0 ≤ √(E 0) + δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [show S 0 ^ 2 = E 0 + δ^2 from Real.sq_sqrt (hp _).le]
    nlinarith [Real.sq_sqrt (he 0),Real.sqrt_nonneg (E 0)]
  linarith [hm t]

theorem time_cauchy {f : ℝ → ℝ} (ht : 0 ≤ t) (hf : ContinuousOn f (Icc 0 t)) :
    (∫ x in (0:ℝ)..t, f x) ≤ √t * √(∫ x in (0:ℝ)..t, f x ^ 2) := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  let Q := ∫ x in (0:ℝ)..t, f x
  let k := Q/t
  have H := intervalIntegral.integral_mono_on ht
    ((integrable ht hf).const_mul (2*k))
    ((integrable ht (hf.pow 2)).add (intervalIntegrable_const (c := k^2)))
    (by intro x _; dsimp; nlinarith [sq_nonneg (f x-k)])
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
        (integrable ht (hf.pow 2)) intervalIntegrable_const,intervalIntegral.integral_const,
        sub_zero,smul_eq_mul] at H
  rw [← Real.sqrt_mul ht]
  apply Real.le_sqrt_of_sq_le
  have hk : k*t = Q := div_mul_cancel₀ _ h.ne'
  change 2*k*Q ≤ _ at H
  change Q^2 ≤ _
  rw [← hk] at H ⊢
  simp only [Pi.pow_apply] at H
  nlinarith [mul_le_mul_of_nonneg_left H ht]

/-- Strong time evolution on a finite interval, including continuous traces. -/
structure Path (p r : ℝ → H) (a b : H) (u v : ℝ → ℝ) (c t : ℝ) : Prop where
  time : 0 ≤ t
  cp : ContinuousOn p (Icc 0 t)
  cr : ContinuousOn r (Icc 0 t)
  cu : ContinuousOn u (Icc 0 t)
  cv : ContinuousOn v (Icc 0 t)
  solution : ∀ x ∈ Ioo 0 t, Evolution p r a b u v c x

theorem Path.energy_cont (h : Path p r a b u v c t) :
    ContinuousOn (energy p r) (Icc 0 t) :=
  ((h.cp.norm.pow 2).add (h.cr.norm.pow 2)).div_const 2

theorem Path.work_cont (h : Path p r a b u v c t) :
    ContinuousOn (work p a b u v) (Icc 0 t) :=
  (h.cu.mul (continuousOn_const.inner h.cp)).add (h.cv.mul (continuousOn_const.inner h.cp))

theorem integrated_work (h : Path p r a b u v c t) :
    (∫ x in (0:ℝ)..t, work p a b u v x) = energy p r t - energy p r 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.time h.energy_cont
    (fun x hx => signed_work (h.solution x hx)) (integrable h.time h.work_cont)

theorem source_off (h : Path p r a b (fun _ => 0) (fun _ => 0) c t) :
    energy p r t = energy p r 0 := by
  have hh := integrated_work h
  simp [work] at hh
  linarith

theorem negative_work {T : ℝ} (ht : 0 < T) (hp : p t = -(T • source a b u v t))
    (hg : source a b u v t ≠ 0) : work p a b u v t < 0 := by
  rw [work_eq,hp,inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact neg_neg_of_pos (mul_pos ht (pow_pos (norm_pos_iff.mpr hg) 2))

theorem finite_time (h : Path p r a b u v c t) (hb : Profiles a b ε) :
    √(energy p r t) ≤ √(energy p r 0) + 1 / √(3*ε) * (∫ x in (0:ℝ)..t, drive u v x) ∧
    √(energy p r 0) + 1 / √(3*ε) * (∫ x in (0:ℝ)..t, drive u v x) ≤
      √(energy p r 0) + √(t/(3*ε)) * √(∫ x in (0:ℝ)..t, drive u v x ^ 2) := by
  have hd : ContinuousOn (drive u v) (Icc 0 t) := ((h.cu.pow 2).add (h.cv.pow 2)).sqrt
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    exact sqrt_estimate h.time h.energy_cont h.work_cont (hd.const_mul _)
      (fun x hx => signed_work (h.solution x hx)) (energy_nonneg p r)
      (fun x => mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (work_bound hb p r u v)
  · rw [Real.sqrt_div h.time,div_eq_inv_mul (√t),← one_div, mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (time_cauchy h.time hd) (by positivity))

/-- The right half of the centred tent, on [0, ε]. -/
def halfTent (ε x : ℝ) := (1-x/ε)/ε

theorem tent_integrals (he : 0 < ε) :
    2 * (∫ x in (0:ℝ)..ε, halfTent ε x) = 1 ∧
    2 * (∫ x in (0:ℝ)..ε, (halfTent ε x)^2) = 2/(3*ε) := by
  have ht : Continuous (halfTent ε) := by unfold halfTent; fun_prop
  have hd (x : ℝ) : HasDerivAt (halfTent ε) ((0-1/ε)/ε) x :=
    ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).div_const ε)).div_const ε
  constructor
  · have h₁ (x : ℝ) (_ : x ∈ uIcc 0 ε) :
        HasDerivAt (fun s => -ε^2/2 * (halfTent ε s)^2) (halfTent ε x) x := by
      convert ((hd x).pow 2).const_mul (-ε^2/2) using 1
      norm_num
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h₁ (ht.intervalIntegrable _ _)]
    simp [halfTent,he.ne']
    field_simp
  · have h₂ (x : ℝ) (_ : x ∈ uIcc 0 ε) :
        HasDerivAt (fun s => -ε^2/3 * (halfTent ε s)^3) ((halfTent ε x)^2) x := by
      convert ((hd x).pow 3).const_mul (-ε^2/3) using 1
      norm_num
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ ((ht.pow 2).intervalIntegrable _ _)]
    simp [halfTent,he.ne']
    field_simp

theorem mixed_storage (p₁ p₂ r₁ r₂ : ℝ → H) (α β t : ℝ) :
    energy (fun s => α • p₁ s + β • p₂ s) (fun s => α • r₁ s + β • r₂ s) t =
      α^2 * energy p₁ r₁ t + β^2 * energy p₂ r₂ t +
      α*β*(⟪p₁ t,p₂ t⟫ + ⟪r₁ t,r₂ t⟫) := by
  simp only [energy,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

end TriOctagon.CarrierWork
