module

public import TriOctagon.CarrierWork
public import TriOctagon.PairedGap
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section
noncomputable section

namespace TriOctagon.CutBalance

open MeasureTheory Set Real Shell PairedGap CarrierWork
open Opening (K R sign)
open scoped Topology

def offset := arctan (2/√3)
def cut (upper : Bool) := R * (π - sign upper * offset)
def curve (i : Panel) (s : ℝ) := path i (s/R)
def power (i : Panel) (upper : Bool) (j : ℝ) :=
  j * dot (outward i upper) (deriv (curve i) (cut upper))

theorem short_arc :
    0 < cut true ∧ cut true < cut false ∧ cut false < 2*π*R ∧
    cut false - cut true < π*R := by
  have hp : 0 < offset := arctan_pos.mpr (by positivity)
  have hq : offset < π/2 := arctan_lt_pi_div_two _
  have hr := radius_pos
  have hh := mul_lt_mul_of_pos_left hq hr
  have hg := mul_pos hr hp
  simp only [cut,sign,ite_true,Bool.false_eq_true,ite_false]
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem cut_angles (b : Bool) :
    cos (cut b / R) = -√3/√7 ∧ sin (cut b / R) = sign b * 2/√7 := by
  have hr := radius_pos.ne'
  have hd : 1 + (2/√3)^2 = 7/3 := by
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [cut,mul_div_cancel_left₀ _ hr,cos_pi_sub,sin_pi_sub]
  cases b <;> simp [sign,offset,sin_arctan,cos_arctan,hd,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 7)]
    <;> field_simp <;> trivial

theorem cut_geometry (i : Panel) (b : Bool) :
    curve i (cut b) = contact i b ∧
    HasDerivAt (curve i) ((-sign b) • outward i b) (cut b) := by
  obtain ⟨hc,hs⟩ := cut_angles b
  constructor
  · rw [curve,path,hc,hs]
    unfold contact
    congr 1
    · rw [constants.2,← a_eq]
      unfold PairedGap.c
      field_simp
      ring
    · rw [constants.2]
      field_simp
  · have hh := (path_velocity i (cut b / R)).scomp (cut b)
      ((hasDerivAt_id' (cut b)).div_const R)
    rw [hc,hs] at hh
    have hr := radius_pos.ne'
    convert hh using 1
    · rfl
    cases b <;> simp [outward,sign,Prod.ext_iff] <;>
      refine ⟨?_,?_,?_⟩ <;> field_simp

theorem signed_cut (i : Panel) (j k : ℝ) :
    power i true j = -j ∧ power i false k = k := by
  have h (b : Bool) : dot (outward i b) (deriv (curve i) (cut b)) = -sign b := by
    rw [(cut_geometry i b).2.deriv]
    have he (s : ℝ) (x : Point) : dot x (s • x) = s*dot x x := by
      simp [dot]
      ring
    rw [he,outward_unit,mul_one]
  simp [power,h,sign]

/-- Differentiation under the fixed spatial integral. -/
theorem derivative_inside {F : ℝ → ℝ → ℝ} (h : ContDiff ℝ 1 (Function.uncurry F)) (a b t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..b, F x s)
      (∫ s in a..b, deriv (fun x => F x s) t) t := by
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := F) (x₀ := t) (a := a) (b := b)
    Filter.univ_mem h.contDiffOn).hasDerivAt
  have hc : Continuous (fun s => fderiv ℝ (fun x => F x s) t) := by
    have hh (s : ℝ) : fderiv ℝ (fun x => F x s) t =
        (fderiv ℝ (Function.uncurry F) (t,s)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      (((h.differentiable one_ne_zero) (t,s)).hasFDerivAt.comp
        (f := fun x : ℝ => (x,s)) t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t s)).fderiv
    simp_rw [hh]
    exact ((h.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable a b)] at hd
  simp only [fderiv_apply_one_eq_deriv] at hd
  exact hd

abbrev Field := ℝ → ℝ → ℝ
def stored (p r : Field) (t s : ℝ) := density (p t s) (r t s)
def current (p r : Field) (c t s : ℝ) := flux c (p t s) (r t s)
def arcEnergy (p r : Field) (t : ℝ) :=
  ∫ s in cut true..cut false, stored p r t s
def net (p r g : Field) (c : ℝ) (i : Panel) (t : ℝ) :=
  (∫ s in cut true..cut false, p t s * g t s) -
    power i true (current p r c t (cut true)) -
    power i false (current p r c t (cut false))

structure ClassicalData (p r g : Field) (c : ℝ) : Prop where
  cp : ContDiff ℝ 1 (Function.uncurry p)
  cr : ContDiff ℝ 1 (Function.uncurry r)
  cg : ∀ t, Continuous (g t)
  law : ∀ t s, deriv (fun x => p x s) t + c * deriv (r t) s = g t s ∧
    deriv (fun x => r x s) t + c * deriv (p t) s = 0

variable {p r g : Field} {c : ℝ}

theorem density_smooth (h : ClassicalData p r g c) :
    ContDiff ℝ 1 (Function.uncurry (stored p r)) :=
  ((h.cp.pow 2).add (h.cr.pow 2)).div_const 2

theorem trace_space (hp : ContDiff ℝ 1 (Function.uncurry p)) (t : ℝ) :
    ContDiff ℝ 1 (p t) :=
  hp.comp (contDiff_const (c := t) |>.prodMk contDiff_id)

theorem trace_time (hp : ContDiff ℝ 1 (Function.uncurry p)) (s : ℝ) :
    ContDiff ℝ 1 (fun x => p x s) :=
  hp.comp (contDiff_id.prodMk (contDiff_const (c := s)))

theorem arc_derivative (h : ClassicalData p r g c) (i : Panel) (t : ℝ) :
    HasDerivAt (arcEnergy p r) (net p r g c i t) t := by
  have hl (s : ℝ) : deriv (fun x => stored p r x s) t =
      p t s * g t s - deriv (current p r c t) s := by
    apply eq_sub_of_add_eq
    exact local_balance
      (((trace_time h.cp s).differentiable one_ne_zero t).hasDerivAt)
      (((trace_time h.cr s).differentiable one_ne_zero t).hasDerivAt)
      (((trace_space h.cp t).differentiable one_ne_zero s).hasDerivAt)
      (((trace_space h.cr t).differentiable one_ne_zero s).hasDerivAt)
      (h.law t s).1 (h.law t s).2
  have hj : ContDiff ℝ 1 (current p r c t) :=
    (contDiff_const.mul (trace_space h.cp t)).mul (trace_space h.cr t)
  have hp : IntervalIntegrable (fun s => p t s * g t s) volume (cut true) (cut false) :=
    ((trace_space h.cp t).continuous.mul (h.cg t)).intervalIntegrable
    (μ := volume) (cut true) (cut false)
  have hd := (hj.continuous_deriv le_rfl).intervalIntegrable (μ := volume) (cut true) (cut false)
  have he := derivative_inside (density_smooth h) (cut true) (cut false) t
  simp_rw [hl] at he
  rw [intervalIntegral.integral_sub hp hd,intervalIntegral.integral_deriv_eq_sub
    (fun s _ => hj.differentiable one_ne_zero s) hd] at he
  unfold net
  rw [(signed_cut i _ 0).1,(signed_cut i 0 _).2]
  unfold arcEnergy
  convert he using 1
  ring

theorem short_arc_balance (h : ClassicalData p r g c) (i : Panel) (t₀ t₁ : ℝ) :
    arcEnergy p r t₁ - arcEnergy p r t₀ = ∫ t in t₀..t₁, net p r g c i t := by
  have hd : ContDiff ℝ 1 (arcEnergy p r) :=
    ContDiff.parametric_intervalIntegral (n := 1) (f := Function.uncurry (stored p r))
      (a := cut true) (b := cut false) (density_smooth h)
  have he : deriv (arcEnergy p r) = net p r g c i := funext fun t => (arc_derivative h i t).deriv
  rw [← he]
  exact (intervalIntegral.integral_deriv_eq_sub (fun t _ => hd.differentiable one_ne_zero t)
    ((hd.continuous_deriv le_rfl).intervalIntegrable _ _)).symm

/-- The selected +y median corresponds to panel index 1 in the folded shell. -/
theorem selected (b : Bool) :
    curve 1 (cut b) = axis + ((0,a,sign b*a) : Point) := by
  rw [(cut_geometry _ _).1]
  norm_num [contact,place,axis,normal]

theorem outward_orientation (i : Panel) (b : Bool) :
    0 < dot (outward i b) (contact i b - axis) := by
  have he : dot (outward i b) (contact i b - axis) = a*(2+√3)/√7 := by
    cases b <;> simp [dot,outward,sign,axis,contact,place] <;>
      field_simp <;> linear_combination 2*a*(normal_unit i)
  rw [he]
  have ha := apos
  positivity

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong evolution restricted to the open arc, with the boundary term of
the spatial integration-by-parts formula supplied by the endpoint traces. -/
structure Restricted (P Q G : ℝ → H) (j : Bool → ℝ → ℝ) (c t : ℝ) : Prop where
  law : ∃ ps rs : H, HasDerivAt P (G t - c • rs) t ∧ HasDerivAt Q (-(c • ps)) t ∧
    c * (⟪P t,rs⟫ + ⟪Q t,ps⟫) = j false t - j true t

variable {P Q G : ℝ → H} {j : Bool → ℝ → ℝ}

theorem strong_derivative {t : ℝ} (h : Restricted P Q G j c t) (i : Panel) :
    HasDerivAt (energy P Q)
      (⟪P t,G t⟫ - power i true (j true t) - power i false (j false t)) t := by
  obtain ⟨ps,rs,hp,hr,hs⟩ := h.law
  obtain ⟨ha,hb⟩ := signed_cut i (j true t) (j false t)
  rw [ha,hb,show ⟪P t,G t⟫ - -j true t - j false t =
      (2 * ⟪P t,G t - c • rs⟫ + 2 * ⟪Q t,-(c • ps)⟫) / 2 by
    rw [inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_smul_right]
    linear_combination hs]
  exact (hp.norm_sq.add hr.norm_sq).div_const 2

theorem strong_balance (i : Panel) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hc : ContinuousOn (energy P Q) (Icc t₀ t₁))
    (h : ∀ t ∈ Ioo t₀ t₁, Restricted P Q G j c t)
    (hi : IntervalIntegrable
      (fun t => ⟪P t,G t⟫ - power i true (j true t) - power i false (j false t))
      volume t₀ t₁) :
    energy P Q t₁ - energy P Q t₀ =
      ∫ t in t₀..t₁, ⟪P t,G t⟫ - power i true (j true t) - power i false (j false t) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun t hx => strong_derivative (h t hx) i) hi).symm

end TriOctagon.CutBalance
