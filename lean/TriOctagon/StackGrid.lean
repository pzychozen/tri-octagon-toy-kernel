module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Exact centre geometry of the editable layer grid in TriOcta Lab.
The formula precedes toFixed(6) in return-draw.js. The separation estimate
below allows bounded coordinate errors. Camera coordinates omit the common
screen translation, scale and vertical flip. Counts concern centre lines of
the complete grid, regardless of which poses are grouped for drawing. -/
@[expose] public section
noncomputable section
namespace TriOctagon.StackGrid

variable {n x y z : ℕ}

def center (pitch : ℝ) (i : Fin n) : ℝ :=
  (i.val - ((n : ℝ) - 1) / 2) * pitch

theorem mirror (d : ℝ) (i : Fin n) : center d i.rev = -center d i := by
  have ht : ((i.rev.val : ℝ) + i.val + 1) = n := by
    exact_mod_cast (show i.rev.val + i.val + 1 = n by rw [Fin.val_rev]; omega)
  unfold center
  rw [← ht]
  ring

theorem centered_sum (n : ℕ) (d : ℝ) : ∑ i : Fin n, center d i = 0 := by
  have hr : (∑ i : Fin n, center d i.rev) = ∑ i : Fin n, center d i :=
    Equiv.sum_comp Fin.revPerm (center (n := n) d)
  simp only [mirror, Finset.sum_neg_distrib] at hr
  linarith only [hr]

theorem pitch_difference (d : ℝ) (i j : Fin n) :
    center d j - center d i = (j.val - (i.val : ℝ)) * d := by
  unfold center
  ring

theorem adjacent (d : ℝ) {i j : Fin n} (h : j.val = i.val + 1) :
    center d j - center d i = d := by
  rw [pitch_difference, h]
  push_cast
  ring

theorem spacing {d : ℝ} (hd : 0 ≤ d) {i j : Fin n} (h : i < j) :
    d ≤ center d j - center d i := by
  rw [pitch_difference]
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
  exact le_mul_of_one_le_left hd (by linarith only [h'])

theorem strict_order {d : ℝ} (hd : 0 < d) :
    StrictMono (center (n := n) d) := by
  intro i j h
  exact sub_pos.mp (lt_of_lt_of_le hd (spacing hd.le h))

/-- An axis of the gridSpec span guard bounds every exact centre. -/
theorem span_guard {d : ℝ} (hd : 0 ≤ d) (h : ((n : ℝ) - 1) * d ≤ 200)
    (i : Fin n) : |center d i| ≤ 100 := by
  have lo : (0 : ℝ) ≤ i.val := by exact_mod_cast Nat.zero_le _
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold center
  rw [abs_le]
  constructor
  · linarith only [h, mul_nonneg lo hd]
  · linarith only [h, mul_le_mul_of_nonneg_right hi hd]

/-- Independent errors of up to one millionth preserve strict order
    even at the smallest allowed pitch. -/
theorem rounded_spacing {d : ℝ} (hd : 0.01 ≤ d) {i j : Fin n} (h : i < j)
    {a b : ℝ} (ha : |a - center d i| ≤ 0.000001) (hb : |b - center d j| ≤ 0.000001) :
    0.009998 ≤ b - a := by
  have hs := spacing (show 0 ≤ d by linarith) h
  linarith only [hd, hs, (abs_le.mp ha).2, (abs_le.mp hb).1]

abbrev Cell (x y z : ℕ) := Fin x × Fin y × Fin z

def side (d h : ℝ) (p : Cell x y z) : ℝ × ℝ :=
  (center d p.1, center h p.2.2)

def axial (d : ℝ) (p : Cell x y z) : ℝ × ℝ :=
  (center d p.1, -center d p.2.1)

theorem side_eq {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (p q : Cell x y z) :
    side d h p = side d h q ↔ p.1 = q.1 ∧ p.2.2 = q.2.2 := by
  simp only [side, Prod.mk.injEq, (strict_order hd).injective.eq_iff,
    (strict_order hh).injective.eq_iff]

theorem axial_eq {d : ℝ} (hd : 0 < d) (p q : Cell x y z) :
    axial d p = axial d q ↔ p.1 = q.1 ∧ p.2.1 = q.2.1 := by
  simp only [axial, Prod.mk.injEq, neg_inj, (strict_order hd).injective.eq_iff]

theorem both_views {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (p q : Cell x y z)
    (hs : side d h p = side d h q) (ha : axial d p = axial d q) : p = q := by
  obtain ⟨hx,hz⟩ := (side_eq hd hh p q).mp hs
  exact Prod.ext hx (Prod.ext ((axial_eq hd p q).mp ha).2 hz)

theorem side_depth {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (p : Cell x y z) :
    Nat.card {q : Cell x y z // side d h q = side d h p} = y := by
  let e : Fin y ≃ {q : Cell x y z // side d h q = side d h p} :=
    { toFun := fun j => ⟨(p.1,j,p.2.2), rfl⟩
      invFun := fun q => q.val.2.1
      left_inv := fun _ => rfl
      right_inv := fun q => by
        obtain ⟨hx,hz⟩ := (side_eq hd hh q.val p).mp q.property
        exact Subtype.ext (Prod.ext hx.symm (Prod.ext rfl hz.symm)) }
  rw [← Nat.card_congr e, Nat.card_fin]

theorem axial_depth {d : ℝ} (hd : 0 < d) (p : Cell x y z) :
    Nat.card {q : Cell x y z // axial d q = axial d p} = z := by
  let e : Fin z ≃ {q : Cell x y z // axial d q = axial d p} :=
    { toFun := fun k => ⟨(p.1,p.2.1,k),rfl⟩
      invFun := fun q => q.val.2.2
      left_inv := fun _ => rfl
      right_inv := fun q => by
        obtain ⟨hx,hy⟩ := (axial_eq hd q.val p).mp q.property
        exact Subtype.ext (Prod.ext hx.symm (Prod.ext hy.symm rfl)) }
  rw [← Nat.card_congr e, Nat.card_fin]

theorem side_sites {d h : ℝ} (hd : 0 < d) (hh : 0 < h) (hy : 0 < y) :
    Nat.card (Set.range (side (x := x) (y := y) (z := z) d h)) = x * z := by
  let f := fun u : Fin x × Fin z => side d h (u.1, (⟨0,hy⟩ : Fin y), u.2)
  have hf : Function.Injective f := by
    intro a b h'
    obtain ⟨ha,hb⟩ := (side_eq hd hh (a.1, (⟨0,hy⟩ : Fin y), a.2) (b.1, ⟨0,hy⟩, b.2)).mp h'
    exact Prod.ext ha hb
  have he : Set.range (side (x := x) (y := y) (z := z) d h) = Set.range f := by
    ext w
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(p.1,p.2.2),rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(a.1,⟨0,hy⟩,a.2),rfl⟩
  rw [he, ← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem axial_sites {d : ℝ} (hd : 0 < d) (hz : 0 < z) :
    Nat.card (Set.range (axial (x := x) (y := y) (z := z) d)) = x * y := by
  let f := fun u : Fin x × Fin y => axial d (u.1, u.2, (⟨0,hz⟩ : Fin z))
  have hf : Function.Injective f := by
    intro a b h'
    obtain ⟨ha,hb⟩ := (axial_eq hd (a.1, a.2, (⟨0,hz⟩ : Fin z)) (b.1, b.2, ⟨0,hz⟩)).mp h'
    exact Prod.ext ha hb
  have he : Set.range (axial (x := x) (y := y) (z := z) d) = Set.range f := by
    ext w
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨(p.1,p.2.1),rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨(a.1,a.2,⟨0,hz⟩),rfl⟩
  rw [he, ← Nat.card_congr (Equiv.ofInjective f hf), Nat.card_prod, Nat.card_fin, Nat.card_fin]

theorem cube {d h : ℝ} (hd : 0 < d) (hh : 0 < h) :
    Nat.card (Cell 3 3 3) = 27 ∧
    Nat.card (Set.range (side d h : Cell 3 3 3 → ℝ × ℝ)) = 9 ∧
    Nat.card (Set.range (axial d : Cell 3 3 3 → ℝ × ℝ)) = 9 ∧
    ∀ p : Cell 3 3 3,
      Nat.card {q : Cell 3 3 3 // side d h q = side d h p} = 3 ∧
      Nat.card {q : Cell 3 3 3 // axial d q = axial d p} = 3 := by
  refine ⟨?_, side_sites hd hh (by decide), axial_sites hd (by decide), ?_⟩
  · simp [Cell]
  · exact fun p => ⟨side_depth hd hh p, axial_depth hd p⟩

/- Unit, untilted torus from return-flow.js. These are bounds on envelopes,
   without post-contact offsets. A shared interval permits, but does not
   imply, an actual encounter. -/
def tube : ℝ := (1 + Real.sqrt (1 / 2) - 0.5) / 3
def major : ℝ := 2 * (1 / Real.sqrt 6)

theorem tube_diameter : 0.8047 < 2 * tube ∧ 2 * tube < 0.805 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hn := Real.sqrt_nonneg (1 / 2)
  unfold tube
  constructor <;> nlinarith only [hs, hn]

theorem outer_diameter : 2.437 < 2 * (major + tube) ∧
    2 * (major + tube) < 2.439 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
  have hn : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hm : 0.8164 < major ∧ major < 0.8166 := by
    unfold major
    rw [← mul_div_assoc, lt_div_iff₀ hn, div_lt_iff₀ hn]
    constructor <;> nlinarith only [hs,hn]
  constructor <;> linarith only [hm.1, hm.2, tube_diameter.1, tube_diameter.2]

theorem overlap_pitches : (2.14 : ℝ) < 2 * (major + tube) ∧
    (0.73 : ℝ) < 2 * tube := by
  constructor <;> linarith only [outer_diameter.1,tube_diameter.1]

/-- The exact adjacent-level threshold for a seed radius is half of the
    pitch left over after the tube diameter. This compares vertical
    envelopes only, for undisturbed guides. -/
theorem vertical_threshold (rise radius : ℝ) :
    tube + radius < rise - (tube + radius) ↔ radius < rise / 2 - tube := by
  constructor <;> intro h <;> linarith

/-- At the ordinary rise and default seed radius, even the extremal
    undisturbed seed heights leave over a tenth of a panel width free. -/
theorem ordinary_clearance {i j : Fin n} (h : i < j) {a b : ℝ}
    (ha : a ≤ center 1.11 i + tube) (hb : center 1.11 j - tube ≤ b) :
    0.105 < (b - 0.10) - (a + 0.10) := by
  have hs := spacing (show (0 : ℝ) ≤ 1.11 by norm_num) h
  linarith only [hs,ha,hb,tube_diameter.2]

/-- Vertical coordinate on either sign of the unperturbed guide, including
    the radial bridges where the phase is fixed. -/
def guideZ (i : Fin n) (s θ : ℝ) : ℝ :=
  center 1.11 i + s * tube * Real.cos θ

theorem guide_band (i : Fin n) {s : ℝ} (hs : |s| = 1) (θ : ℝ) :
    |guideZ i s θ - center 1.11 i| ≤ tube := by
  have ht : 0 ≤ tube := by linarith only [tube_diameter.1]
  rw [guideZ, add_sub_cancel_left, abs_mul, abs_mul, hs, one_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht (Real.abs_cos_le_one θ)

theorem guide_clearance {i j : Fin n} (h : i < j) {s t : ℝ}
    (hs : |s| = 1) (ht : |t| = 1) (α β : ℝ) :
    0.105 < (guideZ j t β - 0.10) - (guideZ i s α + 0.10) := by
  apply ordinary_clearance h
  · linarith only [(abs_le.mp (guide_band i hs α)).2]
  · linarith only [(abs_le.mp (guide_band j ht β)).1]

end TriOctagon.StackGrid
