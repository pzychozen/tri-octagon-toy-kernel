module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Width-one folded shell
Paper C v1.0.1, §§2–7,9. Face indices 0,1,2 mean P1,P2,P3 in this order.
The finite incidence proofs use kernel reduction on the given material cycles.
The metric part derives exactly the same identifications from the panel maps.
-/
@[expose] public section
noncomputable section

namespace TriOctagon.Shell

abbrev Panel := Fin 3
abbrev Corner := Fin 8
abbrev Edge := Nat × Nat

/-- Material index order on each outward face. -/
def face (p : Panel) : List Nat :=
  match p.val with
  | 0 => [0, 1, 2, 3, 4, 5, 6, 7]
  | 1 => [3, 8, 9, 10, 11, 12, 13, 4]
  | _ => [10, 14, 15, 0, 7, 16, 17, 11]

def faces : List (List Nat) := [face 0, face 1, face 2]
def label (p : Panel) (i : Corner) := (face p).getD i.val 0
def undirected (e : Edge) : Edge := (min e.1 e.2, max e.1 e.2)
def oriented (c : List Nat) : List Edge := c.zip (c.rotateLeft 1)
def edgesOf (c : List Nat) := (oriented c).map undirected
def material : List Edge := faces.flatMap edgesOf
def vertices : List Nat := faces.flatten.eraseDups
def edges : List Edge := material.eraseDups
def seams : List Edge := edges.filter (fun e => material.count e == 2)
def boundary : List Edge := edges.filter (fun e => material.count e == 1)
def lower : List Nat := [0, 1, 2, 3, 8, 9, 10, 14, 15]
def upper : List Nat := [4, 5, 6, 7, 16, 17, 11, 12, 13]

theorem face_simple : ∀ p : Panel, (face p).length = 8 ∧ (face p).Nodup := by decide

theorem vertex_labels : vertices = List.range 18 := by decide

theorem counts :
    vertices.length = 18 ∧ material.length = 24 ∧ edges.length = 21 ∧
      faces.length = 3 ∧ seams.length = 3 ∧ boundary.length = 18 := by decide

theorem euler :
    (vertices.length : Int) - edges.length + faces.length = 0 := by decide

set_option maxHeartbeats 800000 in
theorem seam_partition :
    seams.Perm [(3,4), (10,11), (0,7)] ∧ edges.Perm (seams ++ boundary) := by decide

/-- Every pair of different faces shares precisely one seam. -/
theorem pairwise_adjacency : ∀ p q : Panel, p ≠ q →
    ((edgesOf (face p)).filter (fun e => (edgesOf (face q)).contains e)).length = 1 := by
  decide

theorem opposite_seam_orientations :
    ∀ e ∈ seams, e ∈ faces.flatMap oriented ∧ (e.2,e.1) ∈ faces.flatMap oriented := by
  decide

set_option maxHeartbeats 800000 in
theorem two_simple_rims :
    lower.length = 9 ∧ upper.length = 9 ∧ (lower ++ upper).Nodup ∧
    (lower ++ upper).Perm vertices ∧
    boundary.Perm (edgesOf lower ++ edgesOf upper) := by decide

abbrev Point := ℝ × ℝ × ℝ

def side : ℝ := Real.sqrt 2 - 1

def corner (i : Corner) : ℝ × ℝ :=
  match i.val with
  | 0 => (-1/2, -side/2)
  | 1 => (-side/2, -1/2)
  | 2 => (side/2, -1/2)
  | 3 => (1/2, -side/2)
  | 4 => (1/2, side/2)
  | 5 => (side/2, 1/2)
  | 6 => (-side/2, 1/2)
  | _ => (-1/2, side/2)

def fold (p : Panel) (β u z : ℝ) : Point :=
  match p.val with
  | 0 => (-1/2 + (1/2-u)*Real.cos β, (1/2-u)*Real.sin β, z)
  | 1 => (u,0,z)
  | _ => (1/2 - (1/2+u)*Real.cos β, (1/2+u)*Real.sin β, z)

def panel (p : Panel) (u z : ℝ) : Point :=
  match p.val with
  | 0 => (-1/4-u/2, Real.sqrt 3/4-Real.sqrt 3/2*u, z)
  | 1 => (u,0,z)
  | _ => (1/4-u/2, Real.sqrt 3/4+Real.sqrt 3/2*u, z)

def atCorner (p : Panel) (i : Corner) := panel p (corner i).1 (corner i).2

def distanceSq (x y : Point) : ℝ :=
  (x.1 - y.1)^2 + (x.2.1 - y.2.1)^2 + (x.2.2 - y.2.2)^2

theorem hinges (β z : ℝ) :
    fold 0 β (1/2) z = fold 1 β (-1/2) z ∧
    fold 2 β (-1/2) z = fold 1 β (1/2) z := by
  norm_num [fold]

theorem free_edges (β z : ℝ) :
    fold 0 β (-1/2) z = fold 2 β (1/2) z ↔ Real.cos β = 1/2 := by
  norm_num [fold]
  constructor <;> intro h <;> linarith

theorem all_closures (β z : ℝ) :
    fold 0 β (-1/2) z = fold 2 β (1/2) z ↔
      ∃ k : ℤ, β = 2*k*Real.pi + Real.pi/3 ∨ β = 2*k*Real.pi - Real.pi/3 := by
  rw [free_edges, ← Real.cos_pi_div_three, eq_comm, Real.cos_eq_cos_iff]

theorem principal_closure {β : ℝ} (h₀ : 0 ≤ β) (hπ : β ≤ Real.pi) (z : ℝ) :
    fold 0 β (-1/2) z = fold 2 β (1/2) z ↔ β = Real.pi/3 := by
  rw [free_edges]
  constructor
  · intro h
    apply Real.strictAntiOn_cos.injOn ⟨h₀, hπ⟩
    · constructor <;> linarith [Real.pi_pos]
    · exact h.trans Real.cos_pi_div_three.symm
  · rintro rfl
    exact Real.cos_pi_div_three

theorem canonical_fold (p : Panel) (u z : ℝ) :
    fold p (Real.pi/3) u z = panel p u z := by
  fin_cases p <;> norm_num [fold, panel, Real.cos_pi_div_three, Real.sin_pi_div_three] <;>
    constructor <;> ring

theorem panel_isometry (p : Panel) (u z v t : ℝ) :
    distanceSq (panel p u z) (panel p v t) = (u-v)^2 + (z-t)^2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [panel, distanceSq] <;>
    linear_combination ((u-v)^2/4) * h

theorem sqrt2_bounds : (4:ℝ)/3 < Real.sqrt 2 ∧ Real.sqrt 2 < 3/2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have pos := Real.sqrt_nonneg 2
  constructor <;> nlinarith

theorem side_bounds : 0 < side ∧ side < 1 := by
  unfold side
  constructor <;> linarith [sqrt2_bounds.1, sqrt2_bounds.2]

theorem all_edge_lengths (p : Panel) (i : Corner) :
    distanceSq (atCorner p i) (atCorner p (i+1)) = side^2 := by
  unfold atCorner
  rw [panel_isometry]
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  fin_cases i <;> norm_num [corner, side] <;>
    first | ring1 | linear_combination (-1/2) * h

/-! Column numbers increase with x and row numbers with z. These two
coordinates separate all vertices of this particular spatial embedding. -/

def column (i : Fin 9) : ℝ :=
  match i.val with
  | 0 => -1/2
  | 1 => -Real.sqrt 2/4
  | 2 => -side/2
  | 3 => -1/2+Real.sqrt 2/4
  | 4 => 0
  | 5 => 1/2-Real.sqrt 2/4
  | 6 => side/2
  | 7 => Real.sqrt 2/4
  | _ => 1/2

def elevation (i : Fin 4) : ℝ :=
  match i.val with
  | 0 => -1/2
  | 1 => -side/2
  | 2 => side/2
  | _ => 1/2

theorem separate_columns : StrictMono column := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [column, side, Fin.castSucc, Fin.succ] <;>
    linarith [sqrt2_bounds.1, sqrt2_bounds.2]

theorem separate_rows : StrictMono elevation := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [elevation, Fin.castSucc, Fin.succ] <;>
    linarith [side_bounds.1, side_bounds.2]

def codes : List (Fin 9 × Fin 4) :=
  [(4,1), (3,0), (1,0), (0,1), (0,2), (1,3), (3,3), (4,2),
   (2,0), (6,0), (8,1), (8,2), (6,3), (2,3), (7,0), (5,0),
   (5,3), (7,3)]

def code (i : Nat) : Fin 9 × Fin 4 := codes.getD i (0,0)

def depth (i : Fin 9) : ℝ :=
  match i.val with
  | 1 | 7 => Real.sqrt 3/2 - (Real.sqrt 3 * Real.sqrt 2)/4
  | 3 | 5 => (Real.sqrt 3 * Real.sqrt 2)/4
  | 4 => Real.sqrt 3/2
  | _ => 0

def welded (i : Nat) : Point :=
  (column (code i).1, depth (code i).1, elevation (code i).2)

theorem label_range : ∀ p : Panel, ∀ i : Corner, label p i < 18 := by decide

set_option maxHeartbeats 800000 in
theorem code_unique :
    ∀ i j : Fin 18, code i.val = code j.val → i = j := by decide

theorem welded_unique {i j : Nat} (hi : i < 18) (hj : j < 18)
    (h : welded i = welded j) : i = j := by
  have hx : column (code i).1 = column (code j).1 := congrArg Prod.fst h
  have hz : elevation (code i).2 = elevation (code j).2 :=
    congrArg (fun x : Point => x.2.2) h
  have hc := Prod.ext (separate_columns.injective hx) (separate_rows.injective hz)
  exact congrArg Fin.val (code_unique ⟨i,hi⟩ ⟨j,hj⟩ hc)

set_option maxHeartbeats 2500000 in
theorem welded_realization (p : Panel) (i : Corner) :
    atCorner p i = welded (label p i) := by
  fin_cases p <;> fin_cases i <;>
    norm_num [atCorner, corner, panel, welded, label, face, code, codes,
      column, elevation, depth, side, List.getD] <;>
    first | ring1 | constructor <;> ring

/-- No unstated welding tolerance and no additional coincident material vertices. -/
theorem weld_iff (p q : Panel) (i j : Corner) :
    atCorner p i = atCorner q j ↔ label p i = label q j := by
  rw [welded_realization, welded_realization]
  exact ⟨welded_unique (label_range p i) (label_range q j), congrArg welded⟩

/-! The exact octagon as an intersection of eight closed half-planes. -/

def inOctagon (u z : ℝ) : Prop :=
  |u| ≤ 1/2 ∧ |z| ≤ 1/2 ∧ |u|+|z| ≤ (1+side)/2

theorem corners_inside (i : Corner) : inOctagon (corner i).1 (corner i).2 := by
  have hs : 0 ≤ side := side_bounds.1.le
  fin_cases i <;> norm_num [inOctagon, corner, neg_div, abs_div, abs_of_nonneg hs] <;>
    constructor <;> linarith [side_bounds.2]

def sectionAt (z : ℝ) : Set Point :=
  {x | ∃ p u, inOctagon u z ∧ x = panel p u z}

/-- The three full straight segments at height z. -/
def perimeter (z : ℝ) : Set Point :=
  {x | ∃ p u, |u| ≤ 1/2 ∧ x = panel p u z}

theorem unit_segments (p : Panel) (z : ℝ) :
    distanceSq (panel p (-1/2) z) (panel p (1/2) z) = 1 := by
  rw [panel_isometry]
  ring

theorem band_iff (z : ℝ) : sectionAt z = perimeter z ↔ |z| ≤ side/2 := by
  constructor
  · intro h
    have ht : panel 1 (1/2) z ∈ sectionAt z := by
      rw [h]
      exact ⟨1, 1/2, by norm_num, rfl⟩
    obtain ⟨p,u,hu,he⟩ := ht
    have hx := congrArg Prod.fst he
    have hb := (abs_le.mp hu.1)
    have hw := hu.2.2
    have ha := le_abs_self u
    have hn := neg_le_abs u
    fin_cases p <;> norm_num [panel] at hx <;> linarith
  · intro h
    ext x
    constructor
    · rintro ⟨p,u,hu,rfl⟩
      exact ⟨p,u,hu.1,rfl⟩
    · rintro ⟨p,u,hu,rfl⟩
      exact ⟨p,u,⟨hu, by linarith [side_bounds.2], by linarith⟩, rfl⟩

end TriOctagon.Shell
