import TriOctagon.Symmetry
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

import TriOctagon.Native
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A sharp one-twelfth-turn threshold in the native three-channel map

The angle here is the PRESTAGE phase lag before the synchronous kick.
It differs from the transverse seed coordinate in Paper F.
-/
set_option autoImplicit false
noncomputable section
namespace TriOctagon.Phase309
open TriOctagon.Native Real
open scoped Real

theorem pair_max_iff (a b : ℂ) :
    pair a b = 1 ↔ ∃ k : ℤ, b.arg - a.arg = (2*π) * (1/12 + (k : ℝ)/3) := by
  rw [pair, Real.sin_eq_one_iff]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k, by linarith⟩

theorem pair_min_iff (a b : ℂ) :
    pair a b = -1 ↔ ∃ k : ℤ, b.arg - a.arg = (2*π) * (-1/12 + (k : ℝ)/3) := by
  rw [pair, Real.sin_eq_neg_one_iff]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k, by linarith⟩

theorem angular_grid (φ : ℝ) :
    sin (6*φ) = 0 ↔ ∃ k : ℤ, φ = 2*π*((k : ℝ)/12) := by
  rw [Real.sin_eq_zero_iff]
  constructor <;> rintro ⟨k,h⟩ <;> exact ⟨k, by linarith⟩

/-- At a common numerical angle only. No identification of the two angles. -/
theorem angular_alternation (φ : ℝ) :
    sin (6*φ) = 0 ↔ sin (3*φ) = 0 ∨ |sin (3*φ)| = 1 := by
  rw [show 6*φ = 2*(3*φ) by ring, Real.sin_two_mul, mul_eq_zero, mul_eq_zero]
  have h := Real.sin_sq_add_cos_sq (3*φ)
  constructor
  · rintro ((he|he)|he)
    · norm_num at he
    · exact Or.inl he
    · right
      rw [← abs_one, abs_eq_abs]
      exact (sq_eq_sq_iff_eq_or_eq_neg).mp (by nlinarith)
  · rintro (he|he)
    · exact Or.inl (Or.inr he)
    · rw [← abs_one, abs_eq_abs] at he
      right
      rcases he with h1|h1 <;> nlinarith

def scale (t : ℝ) := (√(1+t^2))⁻¹
def ray (r u : ℝ) : ℂ := ⟨r,r*u⟩
def seed (t : ℝ) : State 3 := fun j => ray (scale t) (if j=0 then -t else t)
def ones : Wells 3 := fun _ => 1
def lag (g t : ℝ) := arctan ((1-2*g)*t) - arctan ((4*g-1)*t)
def stage (ε g t : ℝ) := pre ε g ones (seed t)

theorem pos_scale (t : ℝ) : 0 < scale t := by unfold scale; positivity

theorem normalized (t : ℝ) (j : ZMod 3) : ‖seed t j‖ = 1 := by
  have h : (scale t)^2 * (1+t^2) = 1 := by
    rw [scale,inv_pow,Real.sq_sqrt (by positivity)]
    exact inv_mul_cancel₀ (by positivity)
  have h2 : ‖seed t j‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    unfold seed ray
    split <;> dsimp <;> linarith
  nlinarith [norm_nonneg (seed t j)]

theorem ray_arg {r : ℝ} (hr : 0 < r) (u : ℝ) : (ray r u).arg = arctan u := by
  have h : 0 < (ray r u).re := hr
  have k := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have a := Real.arctan_tan (abs_lt.mp k).1 (abs_lt.mp k).2
  rw [Complex.tan_arg] at a
  have b : (ray r u).im / (ray r u).re = u := by
    change r*u/r = u
    field_simp
  rw [b] at a
  exact a.symm

theorem prestage (ε g t : ℝ) :
    stage ε g t 0 = ray (scale t) ((4*g-1)*t) ∧
    stage ε g t 1 = ray (scale t) ((1-2*g)*t) ∧
    stage ε g t 2 = stage ε g t 1 := by
  have h0 : (0:ZMod 3)-1 = 2 := by decide
  have h1 : (1:ZMod 3)+1 = 2 := by decide
  have h2 : (2:ZMod 3)-1 = 1 := by decide
  have h3 : (2:ZMod 3)+1 = 0 := by decide
  have ne : (2:ZMod 3) ≠ 0 := by decide
  simp only [stage, pre, normalized, lap, h0,h1,h2,h3,zero_add,sub_self,ones]
  simp [seed,ne,ray,Complex.ext_iff]
  ring_nf
  simp

theorem lag_eq (ε g t : ℝ) :
    (stage ε g t 1).arg - (stage ε g t 0).arg = lag g t := by
  rw [(prestage ε g t).1, (prestage ε g t).2.1, ray_arg (pos_scale t), ray_arg (pos_scale t)]
  rfl

theorem endpoints (g : ℝ) (hg : g ≤ 2/7) :
    π/6 ≤ lag g (7/√3) := by
  have hp : 0 < √(3:ℝ) := by positivity
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have h : √(3:ℝ) ≤ (1-2*g)*(7/√3) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith
  have k : (4*g-1)*(7/√3) ≤ (√(3:ℝ))⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff_of_pos_right hp]
    linarith
  have a := arctan_mono h
  have b := arctan_mono k
  rw [Real.arctan_sqrt_three] at a
  rw [Real.arctan_inv_sqrt_three] at b
  unfold lag
  linarith

theorem attain (g : ℝ) (hg : g ≤ 2/7) :
    ∃ t ∈ Set.Icc (0 : ℝ) (7/√3), lag g t = π/6 := by
  have c : Continuous (lag g) := by
    unfold lag
    exact (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  exact intermediate_value_Icc (by positivity) c.continuousOn
    ⟨by simp [lag]; positivity, endpoints g hg⟩



theorem lag_neg (g t : ℝ) : lag g (-t) = -lag g t := by
  simp only [lag,mul_neg,Real.arctan_neg]
  ring

theorem attain_high (g : ℝ) (hg : 2/5 ≤ g) :
    ∃ t : ℝ, lag g t = π/6 := by
  have hp : 0 < √(3:ℝ) := by positivity
  have hs : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hd : 0 < 4*g-1 := by linarith
  let t := √3/(4*g-1)
  have ht : 0 ≤ t := by unfold t; positivity
  have h : (1-2*g)*t ≤ (√(3:ℝ))⁻¹ := by
    unfold t
    rw [← mul_div_assoc, inv_eq_one_div, div_le_div_iff₀ hd hp, mul_assoc, ← sq, hs]
    linarith
  have k : (4*g-1)*t = √(3:ℝ) := by unfold t; field_simp
  have b := arctan_mono h
  rw [Real.arctan_inv_sqrt_three] at b
  have he : π/6 ≤ lag g (-t) := by
    rw [lag_neg,lag,k,Real.arctan_sqrt_three]
    linarith
  have c : Continuous (lag g) := by
    unfold lag
    exact (Real.continuous_arctan.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc' (neg_nonpos.mpr ht) c.continuousOn
    (show π/6 ∈ Set.Icc (lag g 0) (lag g (-t)) from ⟨by simp [lag]; positivity,he⟩)
  exact ⟨u,hu⟩

theorem quadratic {a b : ℝ} (h : arctan a - arctan b = π/6) :
    √3*(a-b) = 1 + a*b := by
  have e : √3*sin (arctan a - arctan b) = cos (arctan a - arctan b) := by
    rw [h, Real.sin_pi_div_six, Real.cos_pi_div_six]
    ring
  rw [Real.sin_sub,Real.cos_sub,Real.sin_arctan,Real.sin_arctan,Real.cos_arctan,
    Real.cos_arctan] at e
  have h1 : 0 < √(1+a^2) := by positivity
  have h2 : 0 < √(1+b^2) := by positivity
  field_simp at e
  linarith

theorem discriminant {g t : ℝ} (h : lag g t = π/6) :
    (((1-2*g)*(4*g-1)*t^2 - 1)^2) = 4 * (7*g-2)*(5*g-2)*t^2 := by
  have h1 := quadratic h
  have h2 := congrArg (fun x : ℝ => x^2) h1
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at h2
  linarith

theorem reachability (ε g : ℝ) :
    (∃ t : ℝ, (stage ε g t 1).arg - (stage ε g t 0).arg = π/6) ↔
      g ≤ 2/7 ∨ 2/5 ≤ g := by
  simp only [lag_eq]
  constructor
  · rintro ⟨t,h⟩
    by_contra! b
    have neg : 4*(7*g-2)*(5*g-2) < 0 :=
      mul_neg_of_pos_of_neg (by have : 0 < 7*g-2 := by linarith
                                positivity) (by linarith)
    have ht : t ≠ 0 := by
      rintro rfl
      simp [lag] at h
      linarith [Real.pi_pos]
    have c := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero ht)
    rw [← discriminant h] at c
    exact (sq_nonneg _).not_gt c
  · rintro (h|h)
    · obtain ⟨t,_,a⟩ := attain g h
      exact ⟨t,a⟩
    · exact attain_high g h

theorem native_kicks (ε g l t : ℝ) :
    kick l (stage ε g t) 0 = 2*l*sin (3*lag g t) ∧
    kick l (stage ε g t) 1 = -l*sin (3*lag g t) ∧
    kick l (stage ε g t) 2 = -l*sin (3*lag g t) := by
  have h0 : (0:ZMod 3)-1 = 2 := by decide
  have h1 : (1:ZMod 3)+1 = 2 := by decide
  have h2 : (2:ZMod 3)-1 = 1 := by decide
  have h3 : (2:ZMod 3)+1 = 0 := by decide
  simp only [kick,h0,h1,h2,h3,zero_add,sub_self,(prestage ε g t).2.2,
    pair,lag_eq]
  constructor
  · ring
  · have he : (stage ε g t 0).arg - (stage ε g t 1).arg = -lag g t := by
      rw [← lag_eq ε g t]
      ring
    simp [he,mul_neg]

theorem lag_window {g : ℝ} (h : 2/7 < g) (k : g < 2/5) (t : ℝ) :
    |lag g t| < π/2 := by
  have hp : 0 < 1-2*g := by linarith
  have hq : 0 < 4*g-1 := by linarith
  have bound : ∀ s : ℝ, 0 ≤ s → |lag g s| < π/2 := by
    intro s hs
    have x := Real.arctan_nonneg.mpr (mul_nonneg hp.le hs)
    have y := Real.arctan_nonneg.mpr (mul_nonneg hq.le hs)
    rw [lag,abs_lt]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((1-2*g)*s),
      Real.arctan_lt_pi_div_two ((4*g-1)*s)]
  rcases le_total 0 t with ht|ht
  · exact bound t ht
  · simpa only [lag_neg,abs_neg] using bound (-t) (neg_nonneg.mpr ht)

theorem no_alias {u : ℝ} (h : |u| < π/2) (k : sin (3*u) = 1) : u = π/6 := by
  obtain ⟨j,hj⟩ := Real.sin_eq_one_iff.mp k
  obtain ⟨lo,hi⟩ := abs_lt.mp h
  rcases lt_trichotomy j 0 with hn|hz|hp
  · have he : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith [Real.pi_pos]
  · subst j
    push_cast at hj
    linarith
  · have he : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith [Real.pi_pos]

theorem signed_reach (ε g : ℝ) :
    (∃ t : ℝ, (stage ε g t 1).arg - (stage ε g t 0).arg = π/6 ∧
      (stage ε g (-t) 1).arg - (stage ε g (-t) 0).arg = -(π/6)) ↔
      g ≤ 2/7 ∨ 2/5 ≤ g := by
  rw [← reachability ε g]
  constructor
  · rintro ⟨t,h,_⟩
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    refine ⟨t,h,?_⟩
    rw [lag_eq,lag_neg,← lag_eq ε g t,h]

/-- The maximum of the unit-strength phase increment is two. -/
theorem kick_bound {n : ℕ} (v : State n) (j : ZMod n) : |kick 1 v j| ≤ 2 := by
  rw [kick,one_mul]
  exact (abs_add_le _ _).trans (by
    unfold pair
    linarith [Real.abs_sin_le_one (3*((v (j-1)).arg - (v j).arg)),
      Real.abs_sin_le_one (3*((v (j+1)).arg - (v j).arg))])

theorem kick_reach (ε g : ℝ) :
    (∃ t : ℝ, kick 1 (stage ε g t) 0 = 2) ↔ g ≤ 2/7 ∨ 2/5 ≤ g := by
  constructor
  · rintro ⟨t,h⟩
    by_contra! bad
    rw [(native_kicks ε g 1 t).1] at h
    have he := no_alias (lag_window bad.1 bad.2 t) (by linarith)
    exact (not_or.mpr ⟨bad.1.not_ge,bad.2.not_ge⟩)
      ((reachability ε g).mp ⟨t,by rw [lag_eq,he]⟩)
  · intro h
    obtain ⟨t,ht⟩ := (reachability ε g).mpr h
    rw [lag_eq] at ht
    refine ⟨t, ?_⟩
    rw [(native_kicks ε g 1 t).1,ht,show 3*(π/6)=π/2 by ring,Real.sin_pi_div_two]
    ring

theorem historical_kicks (ε l : ℝ) :
    ∃ t : ℝ, ∀ s ∈ ({1, -1} : Set ℝ),
      kick l (stage ε (1/5) (s*t)) 0 = 2*l*s ∧
      kick l (stage ε (1/5) (s*t)) 1 = -l*s ∧
      kick l (stage ε (1/5) (s*t)) 2 = -l*s := by
  obtain ⟨t,_,h⟩ := attain (1/5) (by norm_num)
  refine ⟨t,?_⟩
  intro s hs
  have he : sin (3 * lag (1/5) (s*t)) = s := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl|rfl <;>
      simp only [neg_mul,one_mul,lag_neg,h,mul_neg,Real.sin_neg,
        show 3*(π/6)=π/2 by ring,Real.sin_pi_div_two]
  simpa only [he] using native_kicks ε (1/5) l (s*t)

theorem boundary_low {t : ℝ} (h : lag (2/7) t = π/6) : t^2 = 49/3 := by
  have d := discriminant h
  norm_num at d
  nlinarith

theorem boundary_high {t : ℝ} (h : lag (2/5) t = π/6) : t^2 = 25/3 := by
  have d := discriminant h
  norm_num at d
  nlinarith

end TriOctagon.Phase309

/-! Arbitrary unit seeds, allowing two different maximizing branches. -/
set_option autoImplicit false
noncomputable section
namespace TriOctagon.Phase309
open TriOctagon.Native Real TriOctagon.Symmetry

def sum3 (x : State 3) := x 0 + x 1 + x 2
def back (g : ℝ) (v : State 3) : State 3 := fun j => v j - g * sum3 v
def tri (s t : ℝ) : State 3 :=
  fun j => if j = 0 then 1 else if j = 1 then ⟨-√3*s/2,s/2⟩ else ⟨0,-t⟩

theorem graph_pre {x : State 3} (hx : ∀ j, ‖x j‖ = 1) (ε g : ℝ) (j : ZMod 3) :
    pre ε g ones x j = (1-3*(g:ℂ))*x j + g * sum3 x := by
  have h0 : (0:ZMod 3)-1 = 2 := by decide
  have h1 : (1:ZMod 3)+1 = 2 := by decide
  have h2 : (2:ZMod 3)-1 = 1 := by decide
  have h3 : (2:ZMod 3)+1 = 0 := by decide
  have all : ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases all j with rfl|rfl|rfl <;> simp [pre,ones,hx,lap,sum3,h0,h1,h2,h3] <;> ring

theorem backsolve {v : State 3} {g C : ℝ} (hc : 0 < C) (hv : ∀ j, ‖back g v j‖ = C)
    (ε : ℝ) :
    ∃ x : State 3, (∀ j, ‖x j‖ = 1) ∧
      ∀ j, pre ε g ones x j = ((1-3*(g:ℂ))/(C:ℂ))*v j := by
  let x : State 3 := fun j => back g v j / (C:ℂ)
  have hx : ∀ j, ‖x j‖ = 1 := by
    intro j
    simp [x, hv, abs_of_pos hc, hc.ne']
  refine ⟨x,hx,?_⟩
  intro j
  rw [graph_pre hx]
  simp only [x,sum3,back]
  ring

theorem lengths {r : ℝ} (hr : 0 < r) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1-s^2 = r*s*t ∧ t^2-s^2 = √3*r*s := by
  let F (s : ℝ) := (1-s^2)^2 - (r*s)^2*(s^2+√3*r*s)
  have hf : Continuous F := by unfold F; fun_prop
  have h1 : F 1 < 0 := by simpa [F] using
    (show 0 < r^2*(1+√3*r) by positivity)
  have h0 : 0 < F 0 := by norm_num [F]
  obtain ⟨s,hs,hf0⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨h1.le,h0.le⟩)
  have hp : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  have hq : s < 1 := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
  have hu : 0 < 1-s^2 := by nlinarith
  refine ⟨s,(1-s^2)/(r*s),hp,by positivity,by field_simp,?_⟩
  rw [div_pow]
  unfold F at hf0
  field_simp
  linarith

theorem backnorm {g s t : ℝ} (hs : (1-2*g)*(1-s^2) = g*s*t)
    (ht : (1-2*g)*(t^2-s^2) = √3*g*s) (j : ZMod 3) :
    ‖back g (tri s t) j‖ = ‖back g (tri s t) 0‖ := by
  have all : ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have h : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have n : (2:ZMod 3) ≠ 0 := by decide
  have m : (2:ZMod 3) ≠ 1 := by decide
  suffices b : ‖back g (tri s t) 0‖^2 = ‖back g (tri s t) j‖^2 by
    nlinarith [norm_nonneg (back g (tri s t) 0),norm_nonneg (back g (tri s t) j)]
  rcases all j with rfl|rfl|rfl
  · rfl
  · simp [Complex.sq_norm,Complex.normSq_apply,back,tri,sum3,n,m]
    linear_combination hs - ((1-2*g)*s^2/4)*h
  · simp [Complex.sq_norm,Complex.normSq_apply,back,tri,sum3,n,m]
    linear_combination hs - ht


theorem tri_pairs {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    pair (tri s t 0) (tri s t 1) = 1 ∧ pair (tri s t 0) (tri s t 2) = 1 := by
  have n : (2:ZMod 3) ≠ 0 := by decide
  have m : (2:ZMod 3) ≠ 1 := by decide
  have hu : ‖tri s t 1‖ = s := by
    have he : ‖tri s t 1‖^2 = s^2 := by
      simp [Complex.sq_norm,Complex.normSq_apply,tri]
      linear_combination (s^2/4)*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
    nlinarith [norm_nonneg (tri s t 1)]
  have hv : ‖tri s t 2‖ = t := by
    have he : ‖tri s t 2‖^2 = t^2 := by
      simp [Complex.sq_norm,Complex.normSq_apply,tri,n,m]
      ring
    nlinarith [norm_nonneg (tri s t 2)]
  simp only [pair, show tri s t 0 = 1 by simp [tri],Complex.arg_one,sub_zero,
    Real.sin_three_mul,Complex.sin_arg,hu,hv]
  simp [tri,n,m]
  constructor <;> field_simp <;> ring


theorem asymmetric_reach (ε : ℝ) {g : ℝ}
    (hg : 0 < g) (hg' : g < 1/2) (hg0 : g ≠ 1/3) :
    ∃ x : State 3, (∀ j, ‖x j‖ = 1) ∧ kick 1 (pre ε g ones x) 0 = 2 := by
  have hd : 0 < 1-2*g := by linarith
  obtain ⟨s,t,hs,ht,h1,h2⟩ := lengths (show 0 < g/(1-2*g) by positivity)
  have hd' : 1-g*2 ≠ 0 := by linarith
  field_simp at h1 h2
  let v := tri s t
  have hnorm : ∀ j, ‖back g v j‖ = ‖back g v 0‖ :=
    backnorm (by linarith) (by linarith)
  have p := tri_pairs hs ht
  have n : (2:ZMod 3) ≠ 0 := by decide
  have m : (2:ZMod 3) ≠ 1 := by decide
  have hv0 : v 0 ≠ 0 := by simp [v,tri]
  have hv1 : v 1 ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp [v,tri] at h
    linarith
  have hv2 : v 2 ≠ 0 := by
    intro he
    have h := congrArg Complex.im he
    simp [v,tri,n,m] at h
    linarith
  have hc : 0 < ‖back g v 0‖ := by
    rw [norm_pos_iff]
    intro h
    have h' : back g v 1 = 0 := norm_eq_zero.mp (by rw [hnorm,h,norm_zero])
    have h'' : v 0 = v 1 := (sub_eq_zero.mp h).trans (sub_eq_zero.mp h').symm
    change tri s t 0 = tri s t 1 at h''
    rw [h'',pair_self] at p
    norm_num at p
  obtain ⟨x,hx,hpre⟩ := backsolve hc hnorm ε
  have q : (1-3*(g:ℂ))/(‖back g v 0‖:ℂ) ≠ 0 := by
    refine div_ne_zero ?_ (by exact_mod_cast hc.ne')
    exact_mod_cast (show (1:ℝ)-3*g ≠ 0 by intro e; apply hg0; linarith)
  refine ⟨x,hx,?_⟩
  have h0 : (0:ZMod 3)-1 = 2 := by decide
  simp only [kick, h0, zero_add, hpre, pair_rotate q hv0 hv1, pair_rotate q hv0 hv2]
  simp [v,p.1,p.2]
  norm_num

theorem all_unit_reach (ε g : ℝ) :
    (∃ x : State 3, (∀ j, ‖x j‖ = 1) ∧ kick 1 (pre ε g ones x) 0 = 2) ↔ g ≠ 1/3 := by
  constructor
  · rintro ⟨x,hx,h⟩ rfl
    norm_num [kick,graph_pre hx] at h
  · intro hg
    by_cases e : g ≤ 2/7 ∨ 2/5 ≤ g
    · obtain ⟨t,ht⟩ := (kick_reach ε g).mpr e
      exact ⟨seed t,normalized t,ht⟩
    · push Not at e
      exact asymmetric_reach ε (by linarith) (by linarith) hg


/-! Both neighbors can in fact realize the nearest branch simultaneously. -/
def near (s t : ℝ) : State 3 :=
  fun j => if j = 0 then 1 else if j = 1 then ⟨√3*s/2,s/2⟩ else ⟨√3*t/2,t/2⟩

theorem near_lengths {r : ℝ} (hr : 2/3 < r) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t=√3*r ∧ (1+2*r)*s*t=3*r^2-1 := by
  have h : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < r := by linarith
  have hd : 0 < 1+2*r := by linarith
  let P := (3*r^2-1)/(1+2*r)
  have hp : 0 < P := div_pos (by nlinarith) hd
  have he : P * (1+2*r) = 3*r^2-1 := div_mul_cancel₀ _ hd.ne'
  have hdisc : 0 ≤ 3*r^2-4*P := by
    apply nonneg_of_mul_nonneg_left _ hd
    nlinarith [mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ 6*r+3 by linarith)]
  let d := √(3*r^2-4*P)
  have ed : d^2 = 3*r^2-4*P := Real.sq_sqrt hdisc
  have hS : (√3*r)^2 = 3*r^2 := by rw [mul_pow,h]
  have hpos : 0 < √3*r := by positivity
  have hless : d < √3*r := by nlinarith
  refine ⟨(√3*r+d)/2,(√3*r-d)/2,by unfold d; positivity,by linarith,by ring,?_⟩
  have hp' : (√3*r+d)/2*((√3*r-d)/2) = P := by nlinarith
  rw [mul_assoc, hp', mul_comm,he]

theorem near_eq {g r s t : ℝ} (hr : (1-2*g)*r=g)
    (hu : s+t=√3*r) (hv : (1+2*r)*s*t=3*r^2-1) :
    (1-2*g)*(1-s^2)-√3*g*t+2*g*s*t=0 := by
  have he : 1-s^2-√3*r*t+2*r*s*t=0 := by
    linear_combination -(s+√3*r)*hu + hv - r^2*(Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  linear_combination (1-2*g)*he + (√3*t-2*s*t)*hr

theorem nearnorm {g s t : ℝ} (hs : (1-2*g)*(1-s^2)-√3*g*t+2*g*s*t=0)
    (ht : (1-2*g)*(1-t^2)-√3*g*s+2*g*t*s=0) (j : ZMod 3) :
    ‖back g (near s t) j‖ = ‖back g (near s t) 0‖ := by
  have all : ∀ i : ZMod 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have h : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have n : (2:ZMod 3) ≠ 0 := by decide
  have m : (2:ZMod 3) ≠ 1 := by decide
  suffices b : ‖back g (near s t) 0‖^2 = ‖back g (near s t) j‖^2 by
    nlinarith [norm_nonneg (back g (near s t) 0),norm_nonneg (back g (near s t) j)]
  rcases all j with rfl|rfl|rfl
  · rfl
  · simp [Complex.sq_norm,Complex.normSq_apply,back,near,sum3,n,m]
    linear_combination hs + (-(1-2*g)*s^2/4+g*s*t/2)*h
  · simp [Complex.sq_norm,Complex.normSq_apply,back,near,sum3,n,m]
    linear_combination ht + (-(1-2*g)*t^2/4+g*s*t/2)*h


theorem near_arg {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ((c:ℂ)*(⟨√3*s/2,s/2⟩:ℂ)).arg - ((c:ℂ)*1).arg = π/6 := by
  have he : (c:ℂ)*(⟨√3*s/2,s/2⟩:ℂ) = ray (c*(√3*s/2)) (√3)⁻¹ := by
    simp [Complex.ext_iff,ray]
    field_simp
  have he' : (c:ℂ)*1 = ray c 0 := by simp [Complex.ext_iff,ray]
  rw [he,he',ray_arg (by positivity),ray_arg hc,Real.arctan_inv_sqrt_three,
    Real.arctan_zero,sub_zero]

theorem positive_scale {x v : State 3} {c ε g : ℝ} (hc : c ≠ 0)
    (hx : ∀ j, ‖x j‖ = 1) (hv : ∀ j, pre ε g ones x j = (c:ℂ)*v j) :
    ∃ y : State 3, (∀ j, ‖y j‖ = 1) ∧
      ∀ j, pre ε g ones y j = (↑|c|:ℂ)*v j := by
  rcases lt_or_gt_of_ne hc with h|h
  · refine ⟨rotate (-1) x,by intro j; simp [rotate,hx],?_⟩
    intro j
    rw [pre_rotate _ _ _ _ (by simp),abs_of_neg h]
    simp [rotate,hv]
  · exact ⟨x,hx,by simpa [abs_of_pos h] using hv⟩

def Twin (v : State 3) : Prop :=
  (v 1).arg - (v 0).arg = π/6 ∧ (v 2).arg - (v 0).arg = π/6


theorem twin_asymmetric (ε : ℝ) {g : ℝ} (hg : 2/7 < g) (hg' : g < 1/2)
    (hg0 : g ≠ 1/3) :
    ∃ x : State 3, (∀ j, ‖x j‖ = 1) ∧ Twin (pre ε g ones x) := by
  have hd : 0 < 1-2*g := by linarith
  let r := g/(1-2*g)
  have hr : (1-2*g)*r = g := by unfold r; field_simp
  obtain ⟨s,t,hs,ht,h1,h2⟩ := near_lengths
    (show 2/3 < r from (lt_div_iff₀ hd).mpr (by linarith))
  let v := near s t
  have hnorm : ∀ j, ‖back g v j‖ = ‖back g v 0‖ :=
    nearnorm (near_eq hr h1 h2) (near_eq hr (by linarith) (by linarith))
  have hc : 0 < ‖back g v 0‖ := by
    rw [norm_pos_iff]
    intro h
    have h' : back g v 1 = 0 := norm_eq_zero.mp (by rw [hnorm,h,norm_zero])
    have h'' : v 0 = v 1 := (sub_eq_zero.mp h).trans (sub_eq_zero.mp h').symm
    have hbad := congrArg Complex.im h''
    simp [v,near] at hbad
    linarith
  obtain ⟨x,hx,hpre⟩ := backsolve hc hnorm ε
  let c := (1-3*g)/‖back g v 0‖
  have hn : c ≠ 0 := div_ne_zero (by intro he; apply hg0; linarith) hc.ne'
  have hpre' : ∀ j, pre ε g ones x j = (c:ℂ)*v j := by
    intro j
    simp [hpre,c]
  obtain ⟨y,hy,hy'⟩ := positive_scale hn hx hpre'
  refine ⟨y,hy,?_⟩
  have n : (2:ZMod 3) ≠ 0 := by decide
  have m : (2:ZMod 3) ≠ 1 := by decide
  unfold Twin
  rw [hy',hy',hy']
  constructor
  · convert near_arg (abs_pos.mpr hn) hs using 1
    simp [v,near]
  · convert near_arg (abs_pos.mpr hn) ht using 1
    simp [v,near,n,m]

theorem twin_reach (ε g : ℝ) :
    (∃ x : State 3, (∀ j, ‖x j‖ = 1) ∧ Twin (pre ε g ones x)) ↔ g ≠ 1/3 := by
  constructor
  · rintro ⟨x,hx,h⟩ rfl
    have hp := h.1
    norm_num [graph_pre hx] at hp
    linarith [Real.pi_pos]
  · intro hg
    by_cases e : g ≤ 2/7 ∨ 2/5 ≤ g
    · obtain ⟨t,ht⟩ := (reachability ε g).mpr e
      refine ⟨seed t,normalized t,ht,?_⟩
      change (stage ε g t 2).arg - (stage ε g t 0).arg = π/6
      rw [(prestage ε g t).2.2,ht]
    · push Not at e
      exact twin_asymmetric ε e.1 (by linarith) hg

end TriOctagon.Phase309
