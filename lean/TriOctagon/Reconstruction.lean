module

public import TriOctagon.Bearings
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! PHASE §3. The five retained numbers and one unit phase. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Bearings
open Native Symmetry Coherence
open scoped Real ComplexConjugate
abbrev Tri := State 3
abbrev Data := Wells 3 × ℝ × ℝ

def keep (x : Tri) : Data :=
  (fun i => ‖x i‖^2, (conj (x 0) * x 1).im, (conj (x 0) * x 2).im)
def retained : Set Data := keep '' {x : Tri | Admitted x}
def areaAt (y : Data) (i : ZMod 3) := if i = 0 then 0 else if i = 1 then y.2.1 else y.2.2
def rep (y : Data) : Tri := fun i =>
  (⟨Real.sqrt (y.1 0 * y.1 i - areaAt y i ^ 2), areaAt y i⟩ : ℂ) /
    (Real.sqrt (y.1 0) : ℂ)
def anchor (x : Tri) := x 0 / (‖x 0‖ : ℂ)

theorem rotate_admitted {x : Tri} (h : Admitted x) {c : ℂ} (hc : ‖c‖ = 1) :
    Admitted (rotate c x) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨c.arg+a, fun p => ?_⟩
  obtain ⟨hl,hu,t,⟨ht1,ht2⟩,ht⟩ := ha p
  have hn : ‖rotate c x p‖ = ‖x p‖ := by change ‖c*x p‖ = _; rw [norm_mul,hc,one_mul]
  have he : rotor c.arg = c := by
    simpa only [rotor,hc,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I c
  rw [hn]
  refine ⟨hl,hu,c.arg+t,⟨by linarith,by linarith⟩,?_⟩
  have hm : rotor (c.arg+t) = c * rotor t := by
    rw [rotor,Complex.ofReal_add,add_mul,Complex.exp_add]
    exact congrArg (· * rotor t) he
  change c * x p = _
  rw [hm,mul_left_comm (‖x p‖:ℂ),← ht]

theorem admitted_ne {x : Tri} (h : Admitted x) (i : ZMod 3) : x i ≠ 0 := by
  obtain ⟨a,ha⟩ := h
  exact norm_ne_zero_iff.mp (by linarith [(ha i).1])

theorem anchor_unit {x : Tri} (h : Admitted x) : ‖anchor x‖ = 1 := by
  rw [anchor,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
    div_self (norm_ne_zero_iff.mpr (admitted_ne h 0))]

theorem anchor_rotate (x : Tri) {c : ℂ} (hc : ‖c‖ = 1) :
    anchor (rotate c x) = c * anchor x := by
  simp only [anchor,rotate,norm_mul,hc,one_mul,mul_div_assoc]

theorem positive_pair {x : Tri} (h : Admitted x) (i : ZMod 3) :
    0 < (conj (x 0)*x i).re := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨h0,_,u,⟨hu1,hu2⟩,hu⟩ := ha 0
  obtain ⟨hi,_,v,⟨hv1,hv2⟩,hv⟩ := ha i
  have hcos : 0 < Real.cos (v-u) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have he : conj (rotor u) * rotor v = rotor (v-u) := by
    rw [rotor,rotor,rotor,← Complex.exp_conj,← Complex.exp_add]
    simp [add_mul,sub_eq_add_neg,add_comm]
  have he' : conj (x 0)*x i = ((‖x 0‖*‖x i‖:ℝ):ℂ) * rotor (v-u) := by
    rw [← he,Complex.ofReal_mul]
    calc
      _ = conj ((‖x 0‖:ℂ)*rotor u) * ((‖x i‖:ℂ)*rotor v) :=
        congrArg₂ (fun b d : ℂ => conj b * d) hu hv
      _ = _ := by rw [map_mul,Complex.conj_ofReal]; ring
  rw [he',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,(rotor_coord _).1]
  exact mul_pos (mul_pos (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/10) h0)
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 9/10) hi)) hcos

theorem keep_area (x : Tri) (i : ZMod 3) : areaAt (keep x) i = (conj (x 0) * x i).im := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl
  · rw [mul_comm,Complex.mul_conj]
    simp [areaAt]
  · rfl
  · rfl

theorem positive_root {x : Tri} (h : Admitted x) (i : ZMod 3) :
    Real.sqrt ((keep x).1 0 * (keep x).1 i - areaAt (keep x) i ^ 2) =
      (conj (x 0) * x i).re := by
  rw [keep_area,← Real.sqrt_sq (positive_pair h i).le]
  congr 1
  have he := Complex.sq_norm_sub_sq_re (conj (x 0)*x i)
  rw [norm_mul,Complex.norm_conj,mul_pow] at he
  simp only [keep]
  linarith

theorem rep_keep {x : Tri} (h : Admitted x) :
    rep (keep x) = rotate (conj (anchor x)) x := by
  funext i
  rw [rep,positive_root h,keep_area]
  change (conj (x 0)*x i) / (Real.sqrt (‖x 0‖^2):ℂ) = _
  rw [Real.sqrt_sq (norm_nonneg _),rotate,anchor,map_div₀,Complex.conj_ofReal]
  ring

theorem rebuild {x : Tri} (h : Admitted x) : rotate (anchor x) (rep (keep x)) = x := by
  rw [rep_keep h]
  funext i
  rw [rotate,rotate,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,anchor_unit h]
  norm_num

theorem keep_rotate (x : Tri) {c : ℂ} (hc : ‖c‖ = 1) :
    keep (rotate c x) = keep x := by
  have he (i : ZMod 3) : conj (rotate c x 0) * rotate c x i = conj (x 0) * x i := by
    simpa only [raw,mul_comm] using congrFun (congrFun (raw_rotate x hc) i) 0
  simp only [keep,he]
  simp only [rotate,norm_mul,hc,one_mul]

theorem rep_props {y : Data} (h : y ∈ retained) :
    Admitted (rep y) ∧ keep (rep y) = y ∧ anchor (rep y) = 1 := by
  obtain ⟨x,hx,rfl⟩ := h
  change Admitted x at hx
  have hc : ‖conj (anchor x)‖ = 1 := by rw [Complex.norm_conj,anchor_unit hx]
  rw [rep_keep hx]
  refine ⟨rotate_admitted hx hc,keep_rotate _ hc,?_⟩
  rw [anchor_rotate _ hc,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq, anchor_unit hx]
  norm_num

def domain := {x : Tri | Admitted x}

def pack (y : ↥retained × Circle) : ↥domain :=
  ⟨rotate y.2 (rep y.1.val),rotate_admitted (rep_props y.1.property).1 y.2.norm_coe⟩

def unpack (x : ↥domain) : ↥retained × Circle :=
  (⟨keep x.val, x.val,x.property,rfl⟩,
   ⟨anchor x.val,mem_sphere_zero_iff_norm.mpr (anchor_unit x.property)⟩)

theorem rep_continuous : Continuous (fun y : ↥retained => rep y.val) := by
  apply continuous_pi
  intro i
  have hn (y : ↥retained) : (Real.sqrt (y.val.1 0) : ℂ) ≠ 0 := by
    obtain ⟨y,x,hx,rfl⟩ := y
    change (Real.sqrt (‖x 0‖^2) : ℂ) ≠ 0
    rw [Real.sqrt_sq (norm_nonneg _)]
    exact_mod_cast norm_ne_zero_iff.mpr (admitted_ne hx 0)
  have ha : Continuous (fun y : ↥retained => areaAt y.val i) := by
    unfold areaAt
    split_ifs <;> fun_prop
  unfold rep
  apply Continuous.div _ _ hn
  · simp_rw [show ∀ a b : ℝ, (⟨a,b⟩ : ℂ) = (a:ℂ)+(b:ℂ)*Complex.I from
      fun a b => (Complex.re_add_im ⟨a,b⟩).symm]
    fun_prop
  · fun_prop

def phaseChart : (↥retained × Circle) ≃ₜ ↥domain where
  toFun := pack
  invFun := unpack
  left_inv := by
    intro a
    exact Prod.ext
      (Subtype.ext ((keep_rotate _ a.2.norm_coe).trans (rep_props a.1.property).2.1))
      (Subtype.ext (by
        change anchor (rotate a.2 (rep a.1.val)) = _
        rw [anchor_rotate _ a.2.norm_coe,(rep_props a.1.property).2.2,mul_one]))
  right_inv := fun x => Subtype.ext (rebuild x.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h := rep_continuous
    apply continuous_pi
    intro i
    exact (continuous_subtypeVal.comp continuous_snd).mul
      ((continuous_apply i).comp (h.comp continuous_fst))
  continuous_invFun := by
    have hi (i : ZMod 3) : Continuous (fun x : ↥domain => x.val i) :=
      (continuous_apply i).comp continuous_subtypeVal
    have hj (i : ZMod 3) : Continuous (fun x : ↥domain => (conj (x.val 0)*x.val i).im) :=
      Complex.continuous_im.comp ((hi 0).conj.mul (hi i))
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      unfold keep
      exact (continuous_pi (fun i => (hi i).norm.pow 2)).prodMk ((hj 1).prodMk (hj 2))
    · apply Continuous.subtype_mk
      unfold anchor
      apply Continuous.div
      · exact hi 0
      · exact Complex.continuous_ofReal.comp (hi 0).norm
      · intro x
        exact_mod_cast norm_ne_zero_iff.mpr (admitted_ne x.property 0)

def next (F : Tri → Tri) (y : Data) : Data := keep (F (rep y))
def increment (F : Tri → Tri) (y : Data) : ℂ := anchor (F (rep y))

variable {eps g l : ℝ} {k : Wells 3}

/-- Precisely the regularity and invariance inherited by PHASE. -/
structure ChartHyp (eps g l : ℝ) (k : Wells 3) : Prop where
  regular : ∀ x : Tri, Admitted x → ∀ i, pre eps g k x i ≠ 0
  invariant : ∀ x : Tri, Admitted x → Admitted (step eps g l k x)

local notation "F" => step eps g l k

theorem next_invariant (h : ChartHyp eps g l k) {y : Data} (hy : y ∈ retained) :
    next F y ∈ retained := ⟨_,h.invariant _ (rep_props hy).1,rfl⟩

theorem increment_unit (h : ChartHyp eps g l k) {y : Data} (hy : y ∈ retained) :
    ‖increment F y‖ = 1 := anchor_unit (h.invariant _ (rep_props hy).1)

theorem lifted_update (h : ChartHyp eps g l k) {y : Data} (hy : y ∈ retained)
    {c : ℂ} (hc : ‖c‖ = 1) :
    F (rotate c (rep y)) = rotate (c*increment F y) (rep (next F y)) := by
  have he := rebuild (h.invariant _ (rep_props hy).1)
  rw [step_rotate _ _ _ _ _ hc (h.regular _ (rep_props hy).1)]
  change rotate c (F (rep y)) = rotate (c*anchor (F (rep y))) (rep (keep (F (rep y))))
  conv_lhs => rhs; rw [← he]
  funext i
  simp [rotate,mul_assoc]

def accumulated (f : Tri → Tri) (y : Data) (t : ℕ) :=
  ∏ j ∈ Finset.range t, increment f ((next f)^[j] y)

theorem history (h : ChartHyp eps g l k) {x : Tri} (hx : Admitted x) (t : ℕ) :
    F^[t] x = rotate (anchor x * accumulated F (keep x) t)
      (rep ((next F)^[t] (keep x))) := by
  have hr (j : ℕ) : (next F)^[j] (keep x) ∈ retained := by
    induction j with
    | zero => exact ⟨x,hx,rfl⟩
    | succ j ih => rw [Function.iterate_succ_apply']; exact next_invariant h ih
  have hu (j : ℕ) : ‖anchor x * accumulated F (keep x) j‖ = 1 := by
    induction j with
    | zero => simp [accumulated,anchor_unit hx]
    | succ j ih =>
      rw [accumulated,Finset.prod_range_succ,← mul_assoc,norm_mul,increment_unit h (hr j),mul_one]
      exact ih
  induction t with
  | zero => simpa [accumulated] using (rebuild hx).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, lifted_update h (hr t) (hu t),
      Function.iterate_succ_apply', accumulated, accumulated, Finset.prod_range_succ, mul_assoc]

end TriOctagon.Bearings
