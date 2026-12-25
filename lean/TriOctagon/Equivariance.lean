module

public import TriOctagon.Attachment

/-!
# Signed channel parity and the unique axial attachment

Paper B §§6–8 and Paper G Proposition 1. Channel coordinates and Cartesian
coordinates both use real triples, with different actions of the generators.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Equivariance

open Shell Readouts Attachment
open scoped ComplexConjugate

def channels (z : Triad) : Point := (cA z, cB z, cC z)
def total (c : Point) : ℝ := c.1 + c.2.1 + c.2.2
def cycle (c : Point) : Point := (c.2.2, c.1, c.2.1)
def swapAC (c : Point) : Point := (c.2.2, c.2.1, c.1)

def rotated (z : Triad) : Triad := fun i => z (i-1)
def swapped (z : Triad) : Triad := fun i => z (2-i)
def vertical (z : Triad) : Triad := fun i => -conj (swapped z i)

theorem transported_pair (i j : Panel) (z w : ℂ) :
    Shell.area i j z w = (conj z * w).im :=
  (signed_area i j z w).trans (area_conj_mul z w)

theorem channel_swap (z : Triad) : channels (swapped z) = -swapAC (channels z) :=
  Prod.ext (area_swap (z 0) (z 1))
    (Prod.ext (area_swap (z 2) (z 0)) (area_swap (z 1) (z 2)))

theorem rotate_channels (z : Triad) : channels (rotated z) = cycle (channels z) := rfl

theorem mirror_channels (z : Triad) : channels (mirror z) = -channels z :=
  Prod.ext (area_conj (z 1) (z 2))
    (Prod.ext (area_conj (z 2) (z 0)) (area_conj (z 0) (z 1)))

theorem vertical_channels (z : Triad) : channels (vertical z) = swapAC (channels z) := by
  have ha (x y : ℂ) : Readouts.area (-conj x) (-conj y) = -Readouts.area x y := by
    rw [← area_conj]
    simp [Readouts.area]
  calc
    channels (vertical z) = -channels (swapped z) :=
      Prod.ext (ha _ _) (Prod.ext (ha _ _) (ha _ _))
    _ = _ := by rw [channel_swap, neg_neg]

/-- The state actions are the actual rotated and reflected tangent vectors. -/
theorem generator_vectors (z : Triad) (i : ZMod 3) :
    embed (rotated z) (i+1) = turn (embed z i) ∧
    embed (mirror z) i = reflectHorizontal (embed z i) ∧
    embed (vertical z) (2-i) = reflectVertical (embed z i) := by
  simp only [embed, rotated, vertical, swapped, mirror, add_sub_cancel_right, sub_sub_cancel,
    turn_decode, horizontal_decode, vertical_decode]
  exact ⟨rfl, rfl, rfl⟩

theorem generator_pairs (z : Triad) (i j : ZMod 3) :
    Readouts.area (rotated z (i+1)) (rotated z (j+1)) = Readouts.area (z i) (z j) ∧
    Readouts.area (mirror z i) (mirror z j) = -Readouts.area (z i) (z j) ∧
    Readouts.area (vertical z (2-i)) (vertical z (2-j)) = -Readouts.area (z i) (z j) := by
  simp [rotated, mirror, vertical, swapped, Readouts.area]
  ring

theorem passive_frame (x y : ℂ) (a b : ℝ) :
    (conj (Native.turn x (-a)) * Complex.exp (((b-a : ℝ) : ℂ) * Complex.I) *
      Native.turn y (-b)).im = Readouts.area x y := by
  rw [area_conj_mul]
  apply congrArg Complex.im
  simp only [Native.turn, map_mul, ← Complex.exp_conj, Complex.ofReal_neg,
    Complex.ofReal_sub, map_neg, Complex.conj_ofReal, Complex.conj_I, neg_mul_neg]
  calc
    _ = conj x * y * (Complex.exp ((a : ℂ)*Complex.I) *
         Complex.exp (((b : ℂ)-a)*Complex.I) * Complex.exp (-(b : ℂ)*Complex.I)) := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add, show (a : ℂ)*Complex.I +
        ((b : ℂ)-a)*Complex.I + -(b : ℂ)*Complex.I = 0 by ring]
      simp

def witness (i : ZMod 3) : ℂ := if i = 0 then 0 else if i = 1 then 1 else Complex.I

theorem cartesian_failure :
    channels (rotated witness) ≠ turn (channels witness) := by
  have h0 : (2 : ZMod 3) ≠ 0 := by decide
  have h1 : (2 : ZMod 3) ≠ 1 := by decide
  have h : channels witness = (1,0,0) := by
    norm_num [channels, cA, cB, cC, Readouts.area, witness, h0, h1]
  rw [rotate_channels, h]
  intro he
  have hx := congrArg Prod.fst he
  norm_num [cycle, turn] at hx

/-! ## Attachment T and its complement -/

def T : Point →ₗ[ℝ] Point where
  toFun c := (c.2.1 - (c.1+c.2.2)/2, Real.sqrt 3 * (c.2.2-c.1)/2, 0)
  map_add' a b := by simp; constructor <;> ring
  map_smul' r a := by simp; constructor <;> ring

theorem columns (c : Point) :
    T c = c.1 • tangent 0 + c.2.1 • tangent 1 + c.2.2 • tangent 2 := by
  norm_num [T, tangent, cross, ez, normal]
  constructor <;> ring

theorem readouts (z : Triad) :
    T (channels z) = (wx z, wy z, 0) ∧ total (channels z) = gamma z := ⟨rfl, rfl⟩

private theorem h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The bilinear form of TᵀT = (3I − eeᵀ)/2 on arbitrary real channel triples. -/
theorem gram_matrix (c d : Point) :
    2 * dot (T c) (T d) = 3 * dot c d - total c * total d := by
  simp [dot, T, total]
  linear_combination ((c.2.2-c.1)*(d.2.2-d.1)/2) * h3

theorem reconstruct_all (c : Point) :
    let w := T c
    ((total c - w.1 - Real.sqrt 3*w.2.1)/3, (total c + 2*w.1)/3,
     (total c - w.1 + Real.sqrt 3*w.2.1)/3) = c := by
  simp [T, total, Prod.ext_iff]
  refine ⟨?_, by ring, ?_⟩
  · linear_combination (c.1-c.2.2)/6 * h3
  · linear_combination (c.2.2-c.1)/6 * h3

theorem kernel (c : Point) : T c = 0 ↔ ∃ r : ℝ, c = (r,r,r) := by
  constructor
  · intro hc
    have h := reconstruct_all c
    rw [hc] at h
    exact ⟨total c / 3, by simpa using h.symm⟩
  · rintro ⟨r,rfl⟩
    simp [T]

theorem in_range (w : Point) : w ∈ LinearMap.range T ↔ w.2.2 = 0 := by
  constructor
  · rintro ⟨c,rfl⟩
    rfl
  · intro hz
    refine ⟨((-w.1 - Real.sqrt 3*w.2.1)/3, 2*w.1/3, (-w.1 + Real.sqrt 3*w.2.1)/3), ?_⟩
    simp [T, Prod.ext_iff, hz]
    exact ⟨by ring, by linear_combination w.2.1 / 3 * h3⟩

def rangePlane : LinearMap.range T ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun w := (w.val.1, w.val.2.1)
  invFun y := ⟨(y.1,y.2,0), (in_range _).mpr rfl⟩
  left_inv w := Subtype.ext (Prod.ext rfl (Prod.ext rfl ((in_range _).mp w.property).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_two : Module.finrank ℝ (LinearMap.range T) = 2 := by
  rw [rangePlane.finrank_eq, Module.finrank_prod]
  simp

/-! ## Real-linear axial intertwiners of all three generators -/

def Equivariant (L : Point →ₗ[ℝ] Point) : Prop :=
  (∀ c, L (cycle c) = turn (L c)) ∧
  (∀ c, L (-c) = -reflectHorizontal (L c)) ∧
  (∀ c, L (swapAC c) = -reflectVertical (L c))

theorem T_equivariant : Equivariant T := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp [T, cycle, turn]
    constructor
    · linear_combination (c.2.2-c.1)/4 * h3
    · ring
  · intro c
    simp [T, reflectHorizontal]
    constructor <;> ring
  · intro c
    simp [T, reflectVertical, swapAC]
    constructor <;> ring

theorem total_actions (c : Point) :
    total (cycle c) = total c ∧ total (-c) = -total c ∧ total (swapAC c) = total c := by
  simp [total, cycle, swapAC]
  exact ⟨by ring, by ring, by ring⟩

private theorem basis_ext {L M : Point →ₗ[ℝ] Point}
    (ha : L (1,0,0) = M (1,0,0)) (hb : L (0,1,0) = M (0,1,0))
    (hc : L (0,0,1) = M (0,0,1)) : L = M := by
  apply LinearMap.ext
  rintro ⟨x,y,z⟩
  have he : (x,y,z) = x • ((1,0,0) : Point) + y • ((0,1,0) : Point) +
      z • ((0,0,1) : Point) := by simp
  rw [he, map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    map_smul, map_smul, map_smul, ha, hb, hc]

theorem scalar_equivariant (r : ℝ) : Equivariant (r • T) := by
  obtain ⟨hc, hh, hv⟩ := T_equivariant
  refine ⟨?_, ?_, ?_⟩
  · intro c
    simp only [LinearMap.smul_apply, hc]
    simp [turn]
    constructor <;> ring
  · intro c
    simp only [LinearMap.smul_apply, hh]
    simp [reflectHorizontal]
  · intro c
    simp only [LinearMap.smul_apply, hv]
    simp [reflectVertical, Prod.ext_iff]

/-- The two mirrors restrict the image of channel B to the ambient x-axis.
Cycling this one column determines the other two. -/
theorem unique_attachment (L : Point →ₗ[ℝ] Point) :
    Equivariant L ↔ ∃! r : ℝ, L = r • T := by
  constructor
  · intro h
    obtain ⟨hc, hh, hv⟩ := h
    let b : Point := (0,1,0)
    let r := (L b).1
    have hy : (L b).2.1 = 0 := by
      have he : L b = -reflectVertical (L b) := hv b
      have hq := congrArg (fun x : Point => x.2.1) he
      simp [reflectVertical] at hq
      linarith only [hq]
    have hz : (L b).2.2 = 0 := by
      have he := hh b
      rw [map_neg] at he
      have hq := congrArg (fun x : Point => x.2.2) he
      simp [reflectHorizontal] at hq
      linarith only [hq]
    have hb : L b = (r • T) b := by
      have ht : T b = (1,0,0) := by norm_num [T,b]
      rw [LinearMap.smul_apply, ht]
      simp [Prod.ext_iff, hy, hz, r]
    have hc' := (scalar_equivariant r).1
    have hcycle : L (cycle b) = (r • T) (cycle b) := by rw [hc, hc', hb]
    have ha : L (cycle (cycle b)) = (r • T) (cycle (cycle b)) := by rw [hc, hc', hcycle]
    refine ⟨r, basis_ext ha hb hcycle, ?_⟩
    intro s hs
    have hs' : (L b).1 = s := by rw [hs]; norm_num [T,b]
    exact hs'.symm
  · rintro ⟨r,rfl,_⟩
    exact scalar_equivariant r

inductive Generator
  | cyclic
  | horizontal
  | verticalMirror

def actState : Generator → Triad → Triad
  | .cyclic => rotated
  | .horizontal => mirror
  | .verticalMirror => vertical

def actChannel : Generator → Point → Point
  | .cyclic => cycle
  | .horizontal => Neg.neg
  | .verticalMirror => swapAC

def actAxial : Generator → Point → Point
  | .cyclic => turn
  | .horizontal => fun w => -reflectHorizontal w
  | .verticalMirror => fun w => -reflectVertical w

/-- Successive shell operations act on the raw triple in channel space
and on the attached vector by the corresponding axial transformations. -/
theorem all_words (gs : List Generator) (z : Triad) :
    channels (gs.foldr actState z) = gs.foldr actChannel (channels z) ∧
    T (channels (gs.foldr actState z)) = gs.foldr actAxial (T (channels z)) := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have hc (x : Triad) : channels (actState g x) = actChannel g (channels x) := by
      cases g
      · exact rotate_channels x
      · exact mirror_channels x
      · exact vertical_channels x
    have ha (c : Point) : T (actChannel g c) = actAxial g (T c) := by
      cases g
      · exact T_equivariant.1 c
      · exact T_equivariant.2.1 c
      · exact T_equivariant.2.2 c
    simp only [List.foldr_cons, hc]
    constructor
    · rw [ih.1]
    · rw [ha, ih.2]

end TriOctagon.Equivariance
