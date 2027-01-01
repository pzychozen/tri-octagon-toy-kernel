module

public import TriOctagon.SRGInnerGap

/-!
# A sharp vertical cutoff after step 322 for the first shared height

The shortfall is measured from the smaller summit, in absolute progression
units. It is zero at a centered split. The bounds below are exact rational
comparisons and do not require computing an approximate square root.
-/

@[expose] public section
namespace TriOctagon.SRGVerticalGap

open TriOctagon.SRGClosest TriOctagon.SRGShared TriOctagon.SRGInnerGap

variable {k u v : ℕ}

noncomputable def shortfall (k u v : ℕ) : ℝ :=
  radius (L k (1+v)) (L k (1+u)) - Real.sqrt (firstSq k u v : ℝ)

def diam (k u v : ℕ) : ℝ := 2 + k*(2 + (u:ℝ) + v)

theorem inner_diameter (k u v : ℕ) :
    2 * radius (L k (1+v)) (L k (1+u)) = diam k u v := by
  unfold radius L diam
  push_cast
  ring

theorem inner_equation (hc : Closest k u v) :
    4 * (Real.sqrt (firstSq k u v : ℝ))^2 + ((k:ℝ)*(v-u : ℝ))^2 =
      (diam k u v)^2 := by
  rw [Real.sq_sqrt (by positivity)]
  have p : (u:ℝ)*v = k+1 := by exact_mod_cast hc.1
  unfold firstSq diam
  push_cast
  nlinarith only [congrArg (fun z : ℝ => ((k:ℝ)^2-k-1)*z) p]

theorem shortfall_pos (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    0 < shortfall k u v ↔ u < v := by
  have e := inner_equation hc
  have r := inner_diameter k u v
  have a : 0 < diam k u v := by unfold diam; positivity
  have b := Real.sqrt_nonneg (firstSq k u v : ℝ)
  unfold shortfall
  constructor
  · intro p
    by_contra! bad
    have q : (v:ℝ) = u := by exact_mod_cast (show v=u by omega)
    rw [q,sub_self,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at e
    nlinarith only [r,p,e,a,b]
  · intro lt
    have q : (u:ℝ)<v := by exact_mod_cast lt
    have t : 0 < (k:ℝ) * (v-u : ℝ) := by positivity
    nlinarith only [r,e,a,b,sq_pos_of_pos t]

theorem baseline :
    847/100 < shortfall 322 17 19 ∧ shortfall 322 17 19 < 848/100 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 37338477)
  have p := Real.sqrt_nonneg (37338477 : ℝ)
  norm_num [shortfall,radius,L,firstSq]
  constructor <;> nlinarith

theorem high_test (hk : 322 < k) (hc : Closest k u v)
    (p : 34 * diam k u v < ((k:ℝ)*(v-u : ℝ))^2) :
    17/2 < shortfall k u v := by
  have b : 17 < diam k u v := by
    have hk' : (322:ℝ)<k := by exact_mod_cast hk
    unfold diam
    nlinarith [Nat.cast_nonneg (α:=ℝ) u,Nat.cast_nonneg (α:=ℝ) v]
  have e := inner_equation hc
  have r := inner_diameter k u v
  have f := Real.sqrt_nonneg (firstSq k u v : ℝ)
  unfold shortfall
  nlinarith only [b,e,r,f,p]

theorem wide_linear (hk : 322 < k) (hc : Closest k u v) (h : u+2 ≤ v) :
    17*u + 36 ≤ k := by
  have e := hc.1
  by_cases lo : u ≤ 16
  · omega
  by_cases mid : u = 17
  · subst u; omega
  have big : 18 ≤ u := by omega
  nlinarith

/-- A factor difference at least two forces a shortfall above 8.5. -/
theorem wide (hk : 322 < k) (hc : Closest k u v) (h : u+2 ≤ v) :
    17/2 < shortfall k u v := by
  apply high_test hk hc
  have hk' : (322:ℝ)<k := by exact_mod_cast hk
  have hk0 := Nat.cast_nonneg (α:=ℝ) k
  have lin : 17*(u:ℝ) + 36 ≤ k := by exact_mod_cast wide_linear hk hc h
  have gap : (u:ℝ)+2 ≤ v := by exact_mod_cast h
  have prod := mul_nonneg (show (0:ℝ) ≤ (4*(k:ℝ)-34)*k by nlinarith)
    (show (0:ℝ) ≤ (v:ℝ)-u-2 by linarith)
  unfold diam
  nlinarith only [mul_le_mul_of_nonneg_left lin hk0,prod,
    sq_nonneg ((k:ℝ)*(v-u-2 : ℝ)),hk']

theorem far_consecutive (hk : 322 < k) (hc : Closest k u (u+1)) (hu : 69 ≤ u) :
    17/2 < shortfall k u (u+1) := by
  apply high_test hk hc
  have hk' : (322:ℝ)<k := by exact_mod_cast hk
  have s : 68*u + 137 ≤ k := by nlinarith [hc.1]
  have sr : 68*(u:ℝ) + 137 ≤ k := by exact_mod_cast s
  unfold diam
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg (α:=ℝ) k), hk']

theorem near_consecutive (hk : 322 < k) (hc : Closest k u (u+1)) (hu : u ≤ 68) :
    shortfall k u (u+1) < 169/20 := by
  have hk' : (322:ℝ)<k := by exact_mod_cast hk
  have s : 5*k ≤ 338*u+471 := by nlinarith [hc.1]
  have sr : 5*(k:ℝ) ≤ 338*u+471 := by exact_mod_cast s
  have e := inner_equation hc
  have r := inner_diameter k u (u+1)
  have f := Real.sqrt_nonneg (firstSq k u (u+1) : ℝ)
  have p : ((k:ℝ)*((↑(u+1 : ℕ):ℝ)-u))^2 <
      (169/5) * (diam k u (u+1) - 169/20) := by
    unfold diam
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left sr (Nat.cast_nonneg (α:=ℝ) k), hk']
  unfold shortfall
  nlinarith only [e,r,f,p]

theorem consecutive_range (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    (v=u+1 ∧ u ≤ 68) ↔ ∃ t : ℕ, 18 ≤ t ∧ t ≤ 68 ∧ k+1=t*(t+1) := by
  constructor
  · rintro ⟨rfl,hi⟩
    have lo : 18 ≤ u := by by_contra! small; nlinarith [hc.1]
    exact ⟨u,lo,hi,hc.1.symm⟩
  · rintro ⟨t,_,hi,p⟩
    have := hc.unique (near_closest p.symm (by omega) (by omega))
    omega

/-- In the qualifying range the inequality is strict. -/
theorem strict_improvement (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v)
    (range : ∃ t : ℕ, 18 ≤ t ∧ t ≤ 68 ∧ k+1=t*(t+1)) :
    0 < shortfall k u v ∧ shortfall k u v < shortfall 322 17 19 := by
  obtain ⟨rfl,hu⟩ := (consecutive_range hk hc h).mpr range
  exact ⟨(shortfall_pos hk hc h).mpr (by omega),
    (near_consecutive hk hc hu).trans (by linarith only [baseline.1])⟩

/-- No upper bound on the progression step or primality hypothesis.
The threshold is the actual vertical drop at the first event for step 322. -/
theorem vertical_iff (hk : 322 < k) (hc : Closest k u v) (h : u ≤ v) :
    0 < shortfall k u v ∧ shortfall k u v ≤ shortfall 322 17 19 ↔
      ∃ t : ℕ, 18 ≤ t ∧ t ≤ 68 ∧ k+1=t*(t+1) := by
  constructor
  · rintro ⟨pos,small⟩
    have lt := (shortfall_pos hk hc h).mp pos
    have cap : shortfall k u v < 17/2 := by linarith only [small,baseline.2]
    have step : v=u+1 := by
      by_contra bad
      exact cap.not_gt (wide hk hc (by omega))
    apply (consecutive_range hk hc h).mp
    refine ⟨step,?_⟩
    subst v
    by_contra! big
    exact cap.not_gt (far_consecutive hk hc big)
  · intro range
    obtain ⟨pos,lt⟩ := strict_improvement hk hc h range
    exact ⟨pos,lt.le⟩

theorem at_4691 :
    843/100 < shortfall 4691 68 69 ∧ shortfall 4691 68 69 < 844/100 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 106287125280)
  have p := Real.sqrt_nonneg (106287125280 : ℝ)
  norm_num [shortfall,radius,L,firstSq]
  constructor <;> nlinarith

theorem at_4829 :
    856/100 < shortfall 4829 69 70 ∧ shortfall 4829 69 70 < 857/100 := by
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 115897308660)
  have p := Real.sqrt_nonneg (115897308660 : ℝ)
  norm_num [shortfall,radius,L,firstSq]
  constructor <;> nlinarith

end TriOctagon.SRGVerticalGap
