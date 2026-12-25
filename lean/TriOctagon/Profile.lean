module

public import TriOctagon.NPC
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.FixedPoints

/-!
# Aligned native amplitude profile

For the fixed PHASE parameters, the aligned real update preserves order on
the amplitude box. Take its least fixed point. A maximal positive difference
between two profiles would strictly shrink at that site, proving uniqueness.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.NPC
open Native Bearings Symmetry

def aligned (y : Site → ℝ) (i : Site) :=
  coeff i (y i) * y i + (y (i-1) + y (i+1))/60

theorem stage_aligned (y : Site → ℝ) :
    stage (fun i => (y i : ℂ)) = fun i => (aligned y i : ℂ) := by
  funext i
  rw [stage_eq, Complex.norm_real, Real.norm_eq_abs]
  unfold aligned coeff
  rw [sq_abs]
  push_cast
  rfl

theorem aligned_bounds {y : Site → ℝ} (h : ∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (i : Site) : aligned y i ∈ Set.Icc (9/10 : ℝ) (11/10) := by
  obtain ⟨_, hl, hu⟩ := coeff_bounds i (h i)
  obtain ⟨hm, hm'⟩ := h (i-1)
  obtain ⟨hp, hp'⟩ := h (i+1)
  unfold aligned
  constructor <;> linarith

def onsiteSlope (i : Site) (x y : ℝ) :=
  1 - 1/30 + (phaseWells i - (x^2 + x*y + y^2))/10

theorem onsite_bounds (i : Site) {x y : ℝ} (hx : x ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hy : y ∈ Set.Icc (9/10 : ℝ) (11/10)) :
    0 ≤ onsiteSlope i x y ∧ onsiteSlope i x y ≤ 83/100 := by
  obtain ⟨hk, hk'⟩ := phaseWells_bounds i
  obtain ⟨hl, hu⟩ := hx
  obtain ⟨hl', hu'⟩ := hy
  unfold onsiteSlope
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hab := mul_le_mul hl hl' (by norm_num) hx0
  have hcd := mul_le_mul hu hu' hy0 (by norm_num)
  constructor <;> nlinarith

theorem aligned_diff (x y : Site → ℝ) (i : Site) :
    aligned x i - aligned y i =
      onsiteSlope i (x i) (y i) * (x i - y i) +
      ((x (i-1) - y (i-1)) + (x (i+1) - y (i+1)))/60 := by
  unfold aligned coeff onsiteSlope
  ring

theorem aligned_mono {x y : Site → ℝ} (hx : ∀ i, x i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hy : ∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10)) (h : x ≤ y) : aligned x ≤ aligned y := by
  intro i
  rw [← sub_nonneg, aligned_diff]
  exact add_nonneg (mul_nonneg (onsite_bounds i (hy i) (hx i)).1 (sub_nonneg.mpr (h i)))
    (div_nonneg (add_nonneg (sub_nonneg.mpr (h (i-1))) (sub_nonneg.mpr (h (i+1)))) (by norm_num))

theorem aligned_exists :
    ∃ y : Site → ℝ, (∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10)) ∧ aligned y = y := by
  let _ : Fact ((9/10 : ℝ) ≤ 11/10) := ⟨by norm_num⟩
  let B := Site → Set.Icc (9/10 : ℝ) (11/10)
  let F : B →o B := {
    toFun := fun x i => ⟨aligned (fun j => (x j).val) i, aligned_bounds (fun j => (x j).property) i⟩
    monotone' := fun {x y} h i =>
      aligned_mono (fun j => (x j).property) (fun j => (y j).property) (fun j => h j) i }
  refine ⟨fun i => (F.lfp i).val, fun i => (F.lfp i).property, ?_⟩
  funext i
  exact congrArg Subtype.val (congrFun F.map_lfp i)

theorem aligned_compare {x y : Site → ℝ} (hx : ∀ i, x i ∈ Set.Icc (9/10 : ℝ) (11/10))
    (hy : ∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10)) (fx : aligned x = x) (fy : aligned y = y) :
    x ≤ y := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j - y j) Finset.univ_nonempty
  have hmax (j : Site) : x j - y j ≤ x i - y i := hi j (Finset.mem_univ j)
  have hdiff := aligned_diff x y i
  rw [fx, fy] at hdiff
  have hle : x i ≤ y i := by
    by_contra! h
    have hs := mul_le_mul_of_nonneg_right (onsite_bounds i (hx i) (hy i)).2
      (sub_nonneg.mpr h.le)
    linarith [hmax (i-1), hmax (i+1)]
  intro j
  linarith [hmax j]

theorem unique_profile :
    ∃! y : Site → ℝ, (∀ i, y i ∈ Set.Icc (9/10 : ℝ) (11/10)) ∧
      stage (fun i => (y i : ℂ)) = (fun i => (y i : ℂ)) := by
  obtain ⟨y, hy, fy⟩ := aligned_exists
  refine ⟨y, ⟨hy, by rw [stage_aligned, fy]⟩, ?_⟩
  rintro x ⟨hx, he⟩
  rw [stage_aligned] at he
  have fx : aligned x = x := by
    funext i
    exact Complex.ofReal_injective (congrFun he i)
  exact le_antisymm (aligned_compare hx hy fx fy) (aligned_compare hy hx fy fx)

end TriOctagon.NPC
