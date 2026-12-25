module

public import TriOctagon.Coherence
public import TriOctagon.Readouts
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Positivity

/-!
# SPR-01 and SGO-01, one deterministic native update of (a,2a,a)

All readouts below are on the signed, labelled ray. The normalized matrix
is interpreted only for positive input amplitude.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.PositiveRay
open Native Readouts

def ray (a : ℝ) : Triad := fun i => if i = 1 then ↑(2*a) else ↑a
def s (a : ℝ) := 25-a^2
def r (a : ℝ) := 17-4*a^2
def direction (a : ℝ) (i : ZMod 3) := if i = 1 then 2*r a else s a
def signed (a : ℝ) (i : ZMod 3) : ℝ := a/20 * direction a i
def output (a : ℝ) : Triad := fun i => signed a i

theorem prestage (a : ℝ) :
    pre (1/20) (1/5) (fun _ => 1) (ray a) = output a := by
  funext i
  have cases3 : ∀ j : ZMod 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have h : (0 : ZMod 3) - 1 = 2 := by decide
  have h' : (1 : ZMod 3) + 1 = 2 := by decide
  have h'' : (2 : ZMod 3) - 1 = 1 := by decide
  have h''' : (2 : ZMod 3) + 1 = 0 := by decide
  have h₂ : (2 : ZMod 3) ≠ 1 := by decide
  rcases cases3 i with rfl | rfl | rfl <;>
    simp only [pre,lap,ray,output,signed,direction,s,r,h,h',h'',h''',h₂,zero_add,sub_self,
      zero_ne_one,↓reduceIte, Complex.norm_real, Real.norm_eq_abs] <;>
    push_cast <;> rw [← Complex.ofReal_pow,sq_abs] <;> push_cast <;> ring

private theorem zero_pair (x y : ℝ) : pair x y = 0 := by
  have h : Real.sin (3*Real.pi) = 0 := by simpa using Real.sin_nat_mul_pi 3
  unfold pair
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy <;>
    first | rw [Complex.arg_ofReal_of_neg hx] | rw [Complex.arg_ofReal_of_nonneg hx]
  all_goals first | rw [Complex.arg_ofReal_of_neg hy] | rw [Complex.arg_ofReal_of_nonneg hy]
  all_goals simp [h]

theorem native_output (a : ℝ) :
    step (1/20) (1/5) (1/30) (fun _ => 1) (ray a) = output a := by
  rw [step,prestage]
  funext i
  simp only [sync,kick,output,zero_pair,zero_add,mul_zero,turn_zero]

theorem raw_inverse (a : ℝ) : 10/83 * (8*signed a 0 - signed a 1) = a := by
  norm_num [signed,direction,r,s]
  ring

def D (a : ℝ) := s a ^ 2 + 2*r a ^ 2

theorem denominator (a : ℝ) : 0 < D a := by
  have e : 4*s a - r a = 83 := by unfold s r; ring
  unfold D
  nlinarith [sq_nonneg (s a), sq_nonneg (r a), sq_nonneg (s a + r a), sq_nonneg (s a - r a),
    congrArg (fun z : ℝ => z^2) e]

def strength (a : ℝ) := a^2 * D a / 200

theorem output_intensity (a : ℝ) : intensity (output a) = strength a := by
  have h : (2 : ZMod 3) ≠ 1 := by decide
  simp [intensity,output,Complex.normSq_apply,signed,direction,strength,D,h]
  ring

theorem output_positive {a : ℝ} (ha : 0 < a) : 0 < intensity (output a) := by
  rw [output_intensity,strength]
  exact div_pos (mul_pos (by positivity) (denominator a)) (by norm_num)

theorem area_axial_zero (a : ℝ) :
    (∀ i j, area (output a i) (output a j) = 0) ∧
    wx (output a) = 0 ∧ wy (output a) = 0 ∧ gamma (output a) = 0 := by
  simp [output,area,wx,wy,gamma,cA,cB,cC]

def rho (a : ℝ) (i j : ZMod 3) := direction a i * direction a j / (2*D a)

theorem normalized_coherence {a : ℝ} (ha : 0 < a) (i j : ZMod 3) :
    Coherence.raw (output a) i j / (intensity (output a) : ℂ) = (rho a i j : ℂ) := by
  rw [output_intensity,Coherence.raw]
  have h : (D a : ℂ) ≠ 0 := by exact_mod_cast (denominator a).ne'
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp only [output,Complex.conj_ofReal]
  norm_num [signed,strength,rho]
  field_simp
  ring

theorem exceptional {a : ℝ} (ha : 0 < a) : rho a 1 1 = 1 ↔ a = 5 := by
  have h : 2*D a ≠ 0 := by have := denominator a; positivity
  rw [rho,div_eq_iff h]
  simp only [direction,↓reduceIte,D,s,r]
  constructor
  · intro e
    have hz : (25-a^2)^2 = 0 := by linarith
    have he := sq_eq_zero_iff.mp hz
    nlinarith
  · rintro rfl
    norm_num

def chart (a : ℝ) := rho a 1 0 / (2*rho a 0 0)

theorem chart_eq {a : ℝ} (ha : 0 < a) (hne : a ≠ 5) : chart a = r a / s a := by
  have hs : s a ≠ 0 := by unfold s; intro he; apply hne; nlinarith
  have hd := (denominator a).ne'
  simp [chart,rho,direction]
  field_simp

theorem coherence_inverse {a : ℝ} (ha : 0 < a) (hne : a ≠ 5) :
    chart a ≠ 4 ∧ Real.sqrt ((17-25*chart a)/(4-chart a)) = a := by
  have hs : s a ≠ 0 := by unfold s; intro he; apply hne; nlinarith
  have h : chart a * s a = r a := by rw [chart_eq ha hne,div_mul_cancel₀ _ hs]
  unfold s r at h
  have hc : chart a ≠ 4 := by intro e; rw [e] at h; linarith
  refine ⟨hc, ?_⟩
  convert Real.sqrt_sq ha.le using 2
  rw [div_eq_iff (sub_ne_zero.mpr hc.symm)]
  linarith

theorem coherence_identifies {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rho a = rho b ↔ a = b := by
  constructor
  · intro he
    have h : a = 5 ↔ b = 5 := by rw [← exceptional ha,← exceptional hb,he]
    by_cases h₀ : a = 5
    · exact h₀.trans (h.mp h₀).symm
    have hc : chart a = chart b := by unfold chart; rw [he]
    exact (coherence_inverse ha h₀).2.symm.trans (by rw [hc,(coherence_inverse hb (h.not.mp h₀)).2])
  · rintro rfl
    rfl

def second := Real.sqrt (382/85)

theorem population_ambiguity :
    2 < second ∧ (∀ i, rho 2 i i = rho second i i) ∧
    rho 2 0 1 = 21/443 ∧ rho second 0 1 = -21/443 := by
  have hs : second^2 = 382/85 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ second := Real.sqrt_nonneg _
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i = 1 <;> norm_num [rho,direction,D,s,r,hs,h]
  all_goals norm_num [rho,direction,D,s,r,hs]

/-! A divided difference gives a direct proof over the entire positive ray. -/

def slope (x y : ℝ) :=
  99/4 * (x+y-644/99)^2 + 33/4 * (y-x)^2 + 15413/99

theorem intensity_difference (a b : ℝ) :
    strength b - strength a = (b^2-a^2) * slope (a^2) (b^2) / 200 := by
  unfold strength slope D s r
  ring

theorem intensity_strict : StrictMonoOn strength (Set.Ici 0) := by
  intro a ha b _ hab
  rw [← sub_pos,intensity_difference]
  have h : 0 ≤ a := ha
  have hp : 0 < b^2-a^2 := by nlinarith
  unfold slope
  positivity

theorem intensity_identifies {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    intensity (output a) = intensity (output b) ↔ a = b := by
  rw [output_intensity,output_intensity]
  exact ⟨intensity_strict.injOn ha.le hb.le, congrArg _⟩

theorem intensity_bijection {I : ℝ} (hI : 0 < I) :
    ∃! a, 0 < a ∧ intensity (output a) = I := by
  let M := 2*I+1
  have hc : Continuous strength := by
    unfold strength D s r
    fun_prop
  have lo : strength 0 = 0 := by norm_num [strength]
  have hi : I < strength M := by
    have hm : M^2 > 2*I := by unfold M; nlinarith
    have hs : 100 < slope (0^2) (M^2) := by
      unfold slope
      linarith [sq_nonneg ((0:ℝ)^2+M^2-644/99),sq_nonneg (M^2-(0:ℝ)^2)]
    have e := intensity_difference 0 M
    rw [lo,sub_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at e
    rw [zero_pow (by decide : 2 ≠ 0)] at hs
    rw [e,lt_div_iff₀ (by norm_num : (0:ℝ) < 200)]
    exact lt_trans (by linarith : I * 200 < M^2 * 100)
      (mul_lt_mul_of_pos_left hs (show 0 < M^2 by linarith))
  obtain ⟨a,⟨ha,_⟩,he⟩ := intermediate_value_Icc (by unfold M; linarith : 0 ≤ M)
    hc.continuousOn (show I ∈ Set.Icc (strength 0) (strength M) from ⟨by linarith,hi.le⟩)
  have h : 0 < a := lt_of_le_of_ne ha (by intro e; rw [← e,lo] at he; linarith)
  refine ⟨a,⟨h,by rw [output_intensity,he]⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  exact intensity_strict.injOn hb.le h.le (by rw [← output_intensity,hb',he])

end TriOctagon.PositiveRay
