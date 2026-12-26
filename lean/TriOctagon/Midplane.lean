module

public import TriOctagon.Shell
public import Mathlib.Data.Finset.Card

/-!
Midpoint obstruction for concentric shells. Each shell uses the welded
material labels of Shell. A plane cut is described in local coordinates.
The final theorem constructs these charts from the two local unit normals
and the original welded shell coordinates. See NGI_FOCUS.md.
-/
@[expose] public section
noncomputable section
namespace TriOctagon.Midplane
open Shell

def sites (p : Panel) := (face p).toFinset
def key (p : Panel) (i : ℕ) : Corner := ⟨((face p).idxOf i)%8, by omega⟩
def u (p : Panel) (i : ℕ) := (corner (key p i)).1
def v (p : Panel) (i : ℕ) := (corner (key p i)).2

theorem cover : vertices.toFinset = sites 0 ∪ sites 1 ∪ sites 2 := by decide
theorem eight : ∀ p : Panel, (sites p).card = 8 := by decide
theorem overlap : ∀ p q : Panel, p ≠ q → (sites p ∩ sites q).card = 2 := by decide
theorem lookup : ∀ p : Panel, ∀ i ∈ sites p, label p (key p i) = i := by decide

theorem labels {p : Panel} {i j : ℕ} (hi : i ∈ sites p) (hj : j ∈ sites p)
    (e : u p i = u p j) (f : v p i = v p j) : i = j := by
  have h : atCorner p (key p i) = atCorner p (key p j) :=
    congrArg₂ (panel p) e f
  simpa only [lookup p i hi,lookup p j hj] using (weld_iff ..).mp h

theorem circle (p : Panel) (i : ℕ) :
    u p i ^ 2 + v p i ^ 2 = (1+side^2)/4 := by
  have e (k : Corner) : (corner k).1^2 + (corner k).2^2 = (1+side^2)/4 := by
    fin_cases k <;> norm_num [corner] <;> ring
  exact e _

def across (p : Panel) (a b : ℝ) (i : ℕ) := a*v p i - b*u p i

theorem circle_cut (p : Panel) (s : Finset ℕ) (a b c : ℝ) (h : 0 < a^2+b^2)
    (line : ∀ i ∈ s ∩ sites p, a*u p i + b*v p i = c) :
    (s ∩ sites p).card ≤ 2 := by
  classical
  rcases (s ∩ sites p).eq_empty_or_nonempty with e | ⟨k,hk⟩
  · simp [e]
  have sq (i : ℕ) (hi : i ∈ s ∩ sites p) :
      (across p a b i)^2 = (a^2+b^2)*((1+side^2)/4)-c^2 := by
    rw [across,← circle p i,← line i hi]
    ring
  refine le_trans (b:=( {across p a b k, -across p a b k} : Finset ℝ).card)
    (Finset.card_le_card_of_injOn (across p a b) ?_ ?_) Finset.card_le_two
  · intro i hi
    have e := sq_eq_sq_iff_eq_or_eq_neg.mp ((sq i hi).trans (sq k hk).symm)
    simpa only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using e
  · intro i hi j hj e
    have f := (line i hi).trans (line j hj).symm
    change across p a b i = across p a b j at e
    unfold across at e
    apply labels (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
    · apply mul_left_cancel₀ (ne_of_gt h)
      linear_combination a*f - b*e
    · apply mul_left_cancel₀ (ne_of_gt h)
      linear_combination b*f + a*e

/-- A plane at distance h from the common center. The three distinct
panel planes are at distance d. Every noncoincident intersection lies
on a line in that panel's unscaled chart, including empty intersections. -/
structure Cut (d h : ℝ) where
  hits : Finset ℕ
  inside : hits ⊆ vertices.toFinset
  coincident : Option Panel
  full : ∀ p, coincident = some p → sites p ⊆ hits ∧ h = d
  charts : ∀ p, coincident ≠ some p → ∃ a b c : ℝ, 0 < a^2 + b^2 ∧
    ∀ i ∈ hits ∩ sites p, a*u p i + b*v p i = c

variable {d h : ℝ}

theorem at_most_two (C : Cut d h) (p : Panel) (e : C.coincident ≠ some p) :
    (C.hits ∩ sites p).card ≤ 2 := by
  obtain ⟨a,b,c,w,t⟩ := C.charts p e
  exact circle_cut p C.hits a b c w t

theorem transverse (C : Cut d h) (e : C.coincident = none) : C.hits.card ≤ 6 := by
  have bound (p : Panel) : (C.hits ∩ sites p).card ≤ 2 :=
    at_most_two C p (by simp [e])
  have eq : C.hits = (C.hits ∩ sites 0) ∪ (C.hits ∩ sites 1) ∪ (C.hits ∩ sites 2) := by
    rw [← Finset.inter_union_distrib_left,← Finset.inter_union_distrib_left,
      ← cover,Finset.inter_eq_left.mpr C.inside]
  rw [eq]
  refine (Finset.card_union_le ..).trans ?_
  exact (Nat.add_le_add ((Finset.card_union_le ..).trans
    (Nat.add_le_add (bound 0) (bound 1))) (bound 2))

theorem no_extra_vertices (C : Cut d h) {p : Panel} (e : C.coincident = some p) :
    C.hits = sites p := by
  have f := (C.full p e).1
  have from_panel (q : Panel) (i : ℕ) (hi : i ∈ C.hits) (hq : i ∈ sites q) :
      i ∈ sites p := by
    by_cases t : p = q
    · exact t.symm ▸ hq
    have bound := at_most_two C q (by simp [e,t])
    have sub : sites p ∩ sites q ⊆ C.hits ∩ sites q := by
      intro j hj
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hj
      exact Finset.mem_inter.mpr ⟨f a,b⟩
    have eq := Finset.eq_of_subset_of_card_le sub (bound.trans_eq (overlap p q t).symm)
    exact (Finset.mem_inter.mp (eq.symm ▸ (Finset.mem_inter.mpr ⟨hi,hq⟩ : i ∈ C.hits ∩ sites q)
      : i ∈ sites p ∩ sites q)).1
  apply Finset.Subset.antisymm _ f
  intro i hi
  have inside := C.inside hi
  rw [cover,Finset.mem_union,Finset.mem_union] at inside
  rcases inside with (a | b) | c
  · exact from_panel 0 i hi a
  · exact from_panel 1 i hi b
  · exact from_panel 2 i hi c

theorem six_or_eight (C : Cut d h) : C.hits.card ≤ 6 ∨ C.hits.card = 8 ∧ h = d := by
  cases e : C.coincident with
  | none => exact .inl (transverse C e)
  | some p => exact .inr ⟨by rw [no_extra_vertices C e,eight], (C.full p e).2⟩

def count {d' : ℝ} (A : Cut d h) (B : Cut d' h) : ℕ := by
  classical
  exact A.hits.card + B.hits.card + (if h = 0 then 1 else 0)

variable {k : ℝ} (hd : 0 < d) (hk : 0 < k) (small : k < 1)
include hd hk

theorem central (A : Cut d 0) (B : Cut (k*d) 0) : count A B ≤ 13 := by
  have a := (six_or_eight A).resolve_right (fun e => (ne_of_gt hd) e.2.symm)
  have b := (six_or_eight B).resolve_right (fun e => (ne_of_gt (mul_pos hk hd)) e.2.symm)
  simp [count]
  omega

omit hk in
include small in
theorem distinct_offsets : k*d < d := mul_lt_of_lt_one_left hd small

include small

theorem bound (A : Cut d h) (B : Cut (k*d) h) : count A B ≤ 14 := by
  by_cases hz : h = 0
  · subst h
    exact (central hd hk A B).trans (by decide)
  simp [count,hz]
  rcases six_or_eight A with a | ⟨a,e⟩ <;> rcases six_or_eight B with b | ⟨b,f⟩
  · omega
  · omega
  · omega
  · exact ((ne_of_lt (distinct_offsets hd small)) (f.symm.trans e)).elim

theorem excludes_35 (A : Cut d h) (B : Cut (k*d) h) : ¬ 35 ≤ count A B :=
  not_le.mpr ((bound hd hk small A B).trans_lt (by decide))

omit hd hk small

/-- The affine equation of the axis midpoint, with the axis unnormalized. -/
def sideOf (a b z : Point) :=
  (z.1-(a.1+b.1)/2)*(b.1-a.1) + (z.2.1-(a.2.1+b.2.1)/2)*(b.2.1-a.2.1) +
  (z.2.2-(a.2.2+b.2.2)/2)*(b.2.2-a.2.2)

theorem bisector (a b z : Point) :
    sideOf a b z = 0 ↔ distanceSq z a = distanceSq z b := by
  unfold sideOf distanceSq
  constructor
  · intro e
    linear_combination 2 * e
  · intro e
    linear_combination e/2

theorem endpoints {a b : Point} (ne : a ≠ b) : sideOf a b a ≠ 0 ∧ sideOf a b b ≠ 0 := by
  have pos (u v : Point) (h : u ≠ v) : 0 < distanceSq u v := by
    unfold distanceSq
    by_contra! he
    refine h (Prod.ext ?_ (Prod.ext ?_ ?_))
    all_goals nlinarith [sq_nonneg (u.1-v.1),sq_nonneg (u.2.1-v.2.1),sq_nonneg (u.2.2-v.2.2)]
  constructor
  · intro e
    have t := (bisector ..).mp e
    simpa [distanceSq] using (t ▸ pos a b ne : 0 < distanceSq a a)
  · intro e
    have t := (bisector ..).mp e
    simpa [distanceSq] using (t ▸ pos b a ne.symm : 0 < distanceSq b b)

/-- Components of a unit cutting normal in three panel frames, with
    a common signed plane offset w and scale s. The last hypothesis
    expresses that no two panel normals are parallel. -/
structure Chart (s d w : ℝ) where
  hits : Finset ℕ
  inside : hits ⊆ vertices.toFinset
  a : Panel → ℝ
  b : Panel → ℝ
  n : Panel → ℝ
  unit : ∀ p, a p^2+b p^2+n p^2 = 1
  separated : ∀ p q, n p^2 = 1 → n q^2 = 1 → p = q
  incidence : ∀ p, ∀ i ∈ sites p,
    i ∈ hits ↔ s*(a p*u p i+b p*v p i)+d*n p = w

variable {w s : ℝ}

def parallelHit (Y : Chart s d w) (p : Panel) := Y.n p^2 = 1 ∧ d*Y.n p = w

theorem contained (Y : Chart s d w) {p : Panel} (hd : 0 < d) (e : parallelHit Y p) :
    sites p ⊆ Y.hits ∧ |w| = d := by
  have a : Y.a p = 0 := by nlinarith [Y.unit p, e.1,sq_nonneg (Y.b p)]
  have b : Y.b p = 0 := by nlinarith [Y.unit p, e.1,sq_nonneg (Y.a p)]
  constructor
  · intro i hi
    rw [Y.incidence p i hi,a,b,e.2]
    ring
  · have n : |Y.n p| = 1 := by
      nlinarith [sq_abs (Y.n p),e.1,abs_nonneg (Y.n p)]
    rw [← e.2,abs_mul,abs_of_pos hd,n,mul_one]

theorem chart_line (Y : Chart s d w) (hs : 0 < s) (p : Panel) (e : ¬ parallelHit Y p) :
    ∃ a b c : ℝ, 0 < a^2+b^2 ∧
    ∀ i ∈ Y.hits ∩ sites p, a*u p i + b*v p i = c := by
  by_cases f : Y.n p^2 = 1
  · have a : Y.a p = 0 := by nlinarith [Y.unit p,f,sq_nonneg (Y.b p)]
    have b : Y.b p = 0 := by nlinarith [Y.unit p,f,sq_nonneg (Y.a p)]
    refine ⟨1,0,0,by norm_num,?_⟩
    intro i hi
    obtain ⟨m,t⟩ := Finset.mem_inter.mp hi
    exact (e ⟨f,by simpa [a,b] using (Y.incidence p i t).mp m⟩).elim
  · refine ⟨Y.a p,Y.b p,(w-d*Y.n p)/s,?_,?_⟩
    · by_contra! bad
      exact f (by nlinarith [Y.unit p,sq_nonneg (Y.a p),sq_nonneg (Y.b p)])
    · intro i hi
      obtain ⟨m,t⟩ := Finset.mem_inter.mp hi
      rw [eq_div_iff (ne_of_gt hs),mul_comm,eq_sub_iff_add_eq]
      exact (Y.incidence p i t).mp m

theorem as_cut (Y : Chart s d w) (hs : 0 < s) (hd : 0 < d) :
    ∃ C : Cut d |w|, C.hits = Y.hits := by
  by_cases e : ∃ p, parallelHit Y p
  · obtain ⟨p,hp⟩ := e
    refine ⟨⟨Y.hits,Y.inside,some p,?_,?_⟩,rfl⟩
    · intro q eq
      cases eq
      exact contained Y hd hp
    · intro q ne
      exact chart_line Y hs q fun hq => ne (congrArg some (Y.separated p q hp.1 hq.1))
  · exact ⟨⟨Y.hits,Y.inside,none,(fun _ h => by cases h),
      fun p _ => chart_line Y hs p (fun z => e ⟨p,z⟩)⟩,rfl⟩

def normalPart (x y : ℝ) (p : Panel) :=
  match p.val with
  | 0 => -Real.sqrt 3*x/2 + y/2
  | 1 => -y
  | _ => Real.sqrt 3*x/2 + y/2

def tangentPart (x y : ℝ) (p : Panel) :=
  match p.val with
  | 0 => -x/2 - Real.sqrt 3*y/2
  | 1 => x
  | _ => -x/2 + Real.sqrt 3*y/2

def projection (x y z : ℝ) (i : ℕ) :=
  x * (welded i).1 + y * ((welded i).2.1 - Real.sqrt 3/6) + z * (welded i).2.2

def marked (s x y z w : ℝ) := vertices.toFinset.filter (fun i => s * projection x y z i = w)

theorem coordinates (x y z : ℝ) (p : Panel) (i : ℕ) (hi : i ∈ sites p) :
    projection x y z i =
    tangentPart x y p*u p i + z*v p i + Real.sqrt 3/6*normalPart x y p := by
  have e : welded i = panel p (u p i) (v p i) := by
    simpa only [lookup p i hi,u,v,atCorner] using (welded_realization p (key p i)).symm
  rw [projection,e]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  fin_cases p <;> norm_num [panel,tangentPart,normalPart] <;> ring_nf <;> rw [hr] <;> ring

theorem local_unit {x y z : ℝ} (e : x^2+y^2+z^2 = 1) (p : Panel) :
    tangentPart x y p ^2 + z^2 + normalPart x y p ^2 = 1 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [← e]
  fin_cases p <;> norm_num [tangentPart,normalPart] <;> ring_nf <;> rw [hr] <;> ring

theorem different_panels {x y z : ℝ} (e : x^2+y^2+z^2 = 1) (p q : Panel)
    (u : normalPart x y p ^ 2 = 1) (v : normalPart x y q ^ 2 = 1) : p = q := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have f : 2*((normalPart x y 0)^2+(normalPart x y 1)^2+(normalPart x y 2)^2)
      = 3*(x^2+y^2) := by
    norm_num [normalPart]
    ring_nf
    rw [hr]
    ring
  have t : 2*((normalPart x y 0)^2+(normalPart x y 1)^2+(normalPart x y 2)^2) ≤ 3 := by
    linarith [sq_nonneg z]
  have all (i : Panel) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases all p with rfl|rfl|rfl <;> rcases all q with rfl|rfl|rfl <;> first | rfl | exfalso
  all_goals linarith only [u,v,t,sq_nonneg (normalPart x y 0),sq_nonneg (normalPart x y 1),
      sq_nonneg (normalPart x y 2)]

theorem concrete {x y z : ℝ} (e : x^2+y^2+z^2 = 1) (hs : 0 < s) (w : ℝ) :
    ∃ C : Cut (s*(Real.sqrt 3/6)) |w|, C.hits = marked s x y z w := by
  have dh : 0 < s*(Real.sqrt 3/6) := by positivity
  have inc (p : Panel) (i : ℕ) (hi : i ∈ sites p) :
      i ∈ marked s x y z w ↔ s*(tangentPart x y p*u p i+z*v p i) +
        s*(Real.sqrt 3/6)*normalPart x y p = w := by
    have coverall : ∀ p : Panel, sites p ⊆ vertices.toFinset := by decide
    rw [marked,Finset.mem_filter,and_iff_right (coverall p hi),coordinates _ _ _ _ _ hi]
    ring_nf
  exact as_cut ⟨marked s x y z w, Finset.filter_subset _ _,tangentPart x y,fun _ => z,
    normalPart x y,local_unit e,different_panels e,inc⟩ hs dh

/-- Any relative rotation, modeled by expressing one unit normal in the
    local frame of each shell. The two choices need not be related. -/
theorem all_rotations {x y z X Y Z : ℝ} (e : x^2+y^2+z^2 = 1) (f : X^2+Y^2+Z^2 = 1)
    (k w : ℝ) (hk : 0 < k) (small : k < 1) :
    (marked 1 x y z w).card + (marked k X Y Z w).card + (if w = 0 then 1 else 0) ≤ 14 := by
  have tmp := concrete e (by norm_num : (0:ℝ)<1) w
  rw [one_mul] at tmp
  obtain ⟨A,ha⟩ := tmp
  obtain ⟨B,hb⟩ := concrete f hk w
  have h := bound (by positivity) hk small A B
  simpa only [count,ha,hb,abs_eq_zero] using h

end TriOctagon.Midplane
