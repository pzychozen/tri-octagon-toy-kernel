module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Scalar H1 on the phase cover. The Lab uses a chosen affine speed. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Clock

def speed (κ r : ℝ) := 1+κ*r
def F (κ r : ℝ) := -(1+κ)*Real.log (1-r) - κ*r
def drive (e A φ : ℝ) := Real.sin (e + A * Real.sin φ)

theorem initial (κ : ℝ) : F κ 0 = 0 := by simp [F]

theorem primitive (κ r : ℝ) (hr : r < 1) :
    HasDerivAt (F κ) (speed κ r / (1-r)) r := by
  have h : 1-r ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hx := hasDerivAt_id' r
  have hl := ((hx.const_sub 1).log h).const_mul (-(1+κ))
  have ht := hl.sub (hx.const_mul κ)
  convert ht using 1
  · rfl
  unfold speed
  field_simp
  ring

theorem increasing (κ : ℝ) (h : 0 ≤ κ) : StrictMonoOn (F κ) (Set.Ico 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
  · exact fun r hr => (primitive κ r hr.2).continuousAt.continuousWithinAt
  · intro r hr
    obtain ⟨h0,h1⟩ := interior_subset hr
    rw [(primitive κ r h1).deriv]
    exact div_pos (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h h0)) (sub_pos.mpr h1)

def Q (κ ν : ℝ) (U r φ : ℝ → ℝ) (t : ℝ) := F κ (r t) - ν*U (φ t)

def Solution (κ ν : ℝ) (s U r φ : ℝ → ℝ) (t : ℝ) : Prop :=
  r t < 1 ∧ HasDerivAt r (ν*(1-r t)*s (φ t)) t ∧
  HasDerivAt φ (speed κ (r t)) t ∧ HasDerivAt U (s (φ t)) (φ t)

variable {κ ν a b : ℝ} {s U r φ : ℝ → ℝ}

theorem integral_derivative {t : ℝ} (h : Solution κ ν s U r φ t) :
    HasDerivAt (Q κ ν U r φ) 0 t := by
  obtain ⟨hr,hr',hp',hu⟩ := h
  have ht := ((primitive κ _ hr).comp t hr').sub ((hu.comp t hp').const_mul ν)
  have hn : 1-r t ≠ 0 := sub_ne_zero.mpr hr.ne'
  convert ht using 1
  · rfl
  field_simp
  ring

theorem first_integral (hab : a < b)
    (h : ∀ t ∈ Set.Icc a b, Solution κ ν s U r φ t) :
    Q κ ν U r φ b = Q κ ν U r φ a := by
  have he := fun t ht => integral_derivative (h t ht)
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope (Q κ ν U r φ) (fun _ => 0) hab
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => he t (Set.Ioo_subset_Icc_self ht))
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne'))

theorem translation (hab : a < b) (h : ∀ t ∈ Set.Icc a b, Solution κ ν s U r φ t)
    {M : ℝ} (hM : U (φ b) - U (φ a) = M) :
    F κ (r b) = F κ (r a) + ν*M := by
  have he := first_integral hab h
  unfold Q at he
  rw [← hM]
  linarith

/-- For a completed turn take M to be the change of primitive over 2π. -/
theorem return_iff (hab : a < b) (h : ∀ t ∈ Set.Icc a b, Solution κ ν s U r φ t)
    (hk : 0 ≤ κ) (ha : 0 ≤ r a) (hb : 0 ≤ r b) :
    r b = r a ↔ ν*(U (φ b) - U (φ a)) = 0 := by
  have he := translation hab h rfl
  constructor
  · intro e
    rw [e] at he
    linarith
  · intro hz
    rw [hz,add_zero] at he
    exact (increasing κ hk).injOn ⟨hb,(h b ⟨hab.le,le_rfl⟩).1⟩
      ⟨ha,(h a ⟨le_rfl,hab.le⟩).1⟩ he

/-- det(λI − [[1,δ],[b,1]]) and a supplied square root of bδ. -/
theorem shear_roots (b δ w z : ℂ) (hw : w^2 = b*δ) :
    (z-1)^2 - b*δ = 0 ↔ z = 1+w ∨ z = 1-w := by
  rw [← hw, sq_sub_sq, mul_eq_zero]
  constructor
  · rintro (h|h)
    · right; linear_combination h
    · left; linear_combination h
  · rintro (h|h)
    · right; rw [h]; ring
    · left; rw [h]; ring

end TriOctagon.Clock
