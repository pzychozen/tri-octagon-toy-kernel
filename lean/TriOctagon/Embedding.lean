module

public import TriOctagon.Transport
public import Mathlib.Tactic.Positivity

/-! Exact finite faces, the cross-section and the two boundary rims. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Shell

def faceSet (p : Panel) : Set Point := {x | ∃ u z, inOctagon u z ∧ x = panel p u z}
def surface : Set Point := {x | ∃ p, x ∈ faceSet p}

/-- Horizontal barycentric coordinates. The index p counts distance
from the support plane of panel p and vanishes on that panel. -/
def bary (x : Point) (p : Panel) : ℝ :=
  match p.val with
  | 0 => 1/2+x.1-Real.sqrt 3*x.2.1/3
  | 1 => 2*Real.sqrt 3*x.2.1/3
  | _ => 1/2-x.1-Real.sqrt 3*x.2.1/3

def floorCoord (x : Point) := min (bary x 0) (min (bary x 1) (bary x 2))
def topCoord (x : Point) := max (bary x 0) (max (bary x 1) (bary x 2))
def roof (x : Point) : ℝ := min (1/2) (1+side/2-topCoord x)

theorem bary_sum (x : Point) : bary x 0 + bary x 1 + bary x 2 = 1 := by
  norm_num [bary]
  ring

theorem bary_ext {x y : Point} (h : ∀ p, bary x p = bary y p) (hz : x.2.2 = y.2.2) :
    x = y := by
  have h1 := h 1
  have h0 := h 0
  norm_num [bary] at h1 h0
  rw [h1] at h0
  exact Prod.ext (by linarith) (Prod.ext h1 hz)

theorem panel_coord (p : Panel) (u z : ℝ) :
    bary (panel p u z) p = 0 ∧ bary (panel p u z) (p+1) = 1/2-u ∧
    bary (panel p u z) (p+2) = 1/2+u ∧ (panel p u z).2.2 = z := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [bary, panel] <;>
    repeat' first | constructor | (ring_nf; norm_num [h]; ring)

theorem bary_cycle (x : Point) (p : Panel) :
    bary x p + bary x (p+1) + bary x (p+2) = 1 := by
  fin_cases p <;> norm_num [bary] <;> ring

theorem three_cases : ∀ p q : Panel, q = p ∨ q = p+1 ∨ q = p+2 := by decide

theorem panel_of_zero {x : Point} {p : Panel} (h : bary x p = 0) :
    x = panel p (1/2-bary x (p+1)) x.2.2 := by
  obtain ⟨a,b,c,d⟩ := panel_coord p (1/2-bary x (p+1)) x.2.2
  apply bary_ext _ d.symm
  intro q
  rcases three_cases p q with rfl|rfl|rfl
  · exact h.trans a.symm
  · linarith
  · linarith [bary_cycle x p]

theorem floor_spec (x : Point) :
    floorCoord x = 0 ↔ (∀ p, 0 ≤ bary x p) ∧ ∃ p, bary x p = 0 := by
  have le (p : Panel) : floorCoord x ≤ bary x p := by
    fin_cases p <;> norm_num [floorCoord]
  constructor
  · intro h
    refine ⟨fun p => h ▸ le p, ?_⟩
    unfold floorCoord at h
    rcases min_choice (bary x 0) (min (bary x 1) (bary x 2)) with he | he
    · exact ⟨0, he.symm.trans h⟩
    · rw [he] at h
      rcases min_choice (bary x 1) (bary x 2) with ht|ht
      · exact ⟨1, ht.symm.trans h⟩
      · exact ⟨2, ht.symm.trans h⟩
  · rintro ⟨h, p, hp⟩
    exact le_antisymm ((le p).trans hp.le) (le_min (h 0) (le_min (h 1) (h 2)))

theorem roof_spec (x : Point) :
    |x.2.2| ≤ roof x ↔ |x.2.2| ≤ 1/2 ∧ ∀ p, bary x p + |x.2.2| ≤ 1+side/2 := by
  rw [roof, le_min_iff, le_sub_comm, topCoord, max_le_iff, max_le_iff]
  constructor
  · rintro ⟨h,h0,h1,h2⟩
    refine ⟨h,fun p => ?_⟩
    fin_cases p <;> norm_num <;> linarith
  · rintro ⟨h,hp⟩
    exact ⟨h, le_sub_iff_add_le.mpr (hp 0), le_sub_iff_add_le.mpr (hp 1),
      le_sub_iff_add_le.mpr (hp 2)⟩

theorem face_spec (x : Point) (p : Panel) :
    x ∈ faceSet p ↔ bary x p = 0 ∧ floorCoord x = 0 ∧ |x.2.2| ≤ roof x := by
  rw [floor_spec, roof_spec]
  constructor
  · rintro ⟨u,z,⟨hu,hz,huz⟩,rfl⟩
    obtain ⟨ha,hb⟩ := abs_le.mp hu
    obtain ⟨a,b,c,d⟩ := panel_coord p u z
    refine ⟨a, ⟨?_,p,a⟩, d.symm ▸ hz, ?_⟩
    · intro q
      rcases three_cases p q with rfl|rfl|rfl <;> linarith
    · intro q
      rw [d]
      rcases three_cases p q with rfl|rfl|rfl <;>
        linarith [side_bounds.1, le_abs_self u, neg_le_abs u]
  · rintro ⟨h,⟨hn,_⟩,hz,hw⟩
    refine ⟨_,_,⟨abs_le.mpr ⟨?_,?_⟩, hz, ?_⟩,panel_of_zero h⟩
    · linarith [bary_cycle x p, hn (p+2)]
    · linarith [hn (p+1)]
    · rw [← le_sub_iff_add_le, abs_le]
      constructor <;> linarith [hw (p+1), hw (p+2), bary_cycle x p]

theorem surface_spec (x : Point) :
    x ∈ surface ↔ floorCoord x = 0 ∧ |x.2.2| ≤ roof x := by
  constructor
  · rintro ⟨p,h⟩
    exact ((face_spec x p).mp h).2
  · rintro ⟨h,hz⟩
    obtain ⟨p,hp⟩ := ((floor_spec x).mp h).2
    exact ⟨p,(face_spec x p).mpr ⟨hp,h,hz⟩⟩

theorem roof_positive (x : Point) (h : floorCoord x = 0) : 0 < roof x := by
  have hn := ((floor_spec x).mp h).1
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  rw [roof, lt_min_iff, lt_sub_comm, topCoord, max_lt_iff, max_lt_iff]
  refine ⟨by norm_num, ?_, ?_, ?_⟩ <;> linarith [side_bounds.1,bary_sum x]

def seamPoint (p : Panel) (z : ℝ) := panel p (1/2) z

theorem seam_other (p : Panel) (z : ℝ) :
    seamPoint p z = panel (p+1) (-1/2) z := by
  fin_cases p <;> norm_num [seamPoint, panel] <;> ring

theorem seam_coord (p : Panel) (z : ℝ) :
    bary (seamPoint p z) p = 0 ∧ bary (seamPoint p z) (p+1) = 0 ∧
    bary (seamPoint p z) (p+2) = 1 ∧ (seamPoint p z).2.2 = z := by
  simpa only [seamPoint, sub_self, add_halves] using panel_coord p (1/2) z

theorem seam_iff (p : Panel) (x : Point) :
    x ∈ faceSet p ∩ faceSet (p+1) ↔ ∃ z, |z| ≤ side/2 ∧ x = seamPoint p z := by
  constructor
  · rintro ⟨hp,hq⟩
    obtain ⟨ha,_,hz⟩ := (face_spec _ _).mp hp
    have hb := ((face_spec _ _).mp hq).1
    have hc := ((roof_spec _).mp hz).2 (p+2)
    refine ⟨x.2.2,by linarith [bary_cycle x p],?_⟩
    simpa [seamPoint,hb] using panel_of_zero ha
  · rintro ⟨z,hz,rfl⟩
    constructor
    · exact ⟨1/2,z,by norm_num [inOctagon]; constructor <;> linarith [side_bounds.2],rfl⟩
    · exact ⟨-1/2,z,by norm_num [inOctagon]; constructor <;> linarith [side_bounds.2],
        seam_other p z⟩

theorem only_pairs (x : Point) : ¬ (∀ p, x ∈ faceSet p) := by
  intro h
  have hn (p : Panel) := ((face_spec _ _).mp (h p)).1
  linarith [hn 0,hn 1,hn 2,bary_sum x]

/-- An affine plane with nonzero normal cannot contain this vertex list. -/
def Nonplanar (rim : List Nat) : Prop :=
  ∀ a b c d : ℝ, (∀ i ∈ rim,
    a*(welded i).1 + b*(welded i).2.1 + c*(welded i).2.2 = d) →
    a = 0 ∧ b = 0 ∧ c = 0

private theorem four_positions (a b c d h x y : ℝ)
    (hh : h ≠ 0) (hy : y ≠ 0)
    (e1 : a*(-side/2) + c*h = d) (e2 : a*(side/2) + c*h = d)
    (e3 : a*x + b*y + c*h = d) (e4 : a*(-1/2) + c*(side*h) = d) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha := (mul_eq_zero.mp (show a*side = 0 by linarith)).resolve_right side_bounds.1.ne'
  rw [ha,zero_mul,zero_add] at e1 e3 e4
  have hb := (mul_eq_zero.mp (show b*y = 0 by linarith)).resolve_right hy
  have hc : c*(h*(1-side)) = 0 := by linear_combination e1-e4
  exact ⟨ha,hb,(mul_eq_zero.mp hc).resolve_right (mul_ne_zero hh (sub_ne_zero.mpr side_bounds.2.ne'))⟩

private theorem depth_pos : 0 < depth 7 := by
  change 0 < Real.sqrt 3/2 - Real.sqrt 3*Real.sqrt 2/4
  have hp : 0 < Real.sqrt 3 := by positivity
  nlinarith [sqrt2_bounds.2]

theorem nonplanar_rims : Nonplanar lower ∧ Nonplanar upper := by
  constructor
  · intro a b c d h
    have h1 := h 8 (by decide)
    have h2 := h 9 (by decide)
    have h3 := h 14 (by decide)
    have h4 := h 3 (by decide)
    apply four_positions a b c d (-1/2) (column 7) (depth 7) (by norm_num) depth_pos.ne'
    all_goals
      norm_num [welded,code,codes,List.getD,column,elevation,depth] at h1 h2 h3 h4 ⊢
      linarith
  · intro a b c d h
    have h1 := h 13 (by decide)
    have h2 := h 12 (by decide)
    have h3 := h 17 (by decide)
    have h4 := h 4 (by decide)
    apply four_positions a b c d (1/2) (column 7) (depth 7) (by norm_num) depth_pos.ne'
    all_goals
      norm_num [welded,code,codes,List.getD,column,elevation,depth] at h1 h2 h3 h4 ⊢
      linarith

def vertexLink (v : Nat) : List Edge :=
  (List.finRange 3).flatMap (fun p =>
    ((List.finRange 8).filter (fun i => label p i == v)).map
      (fun i => (label p (i-1), label p (i+1))))

/-- Either one non-loop edge or two non-loop edges with one common vertex. -/
def intervalLink : List Edge → Bool
  | [(a,b)] => a != b
  | [(a,b),(c,d)] => a != b && c != d && [a,b,c,d].eraseDups.length == 3
  | _ => false

set_option maxHeartbeats 1200000 in
theorem link_intervals : ∀ i : Fin 18, intervalLink (vertexLink i.val) = true ∧
    (vertexLink i.val).length = if i.val ∈ [0,3,4,7,10,11] then 2 else 1 := by decide

end TriOctagon.Shell
