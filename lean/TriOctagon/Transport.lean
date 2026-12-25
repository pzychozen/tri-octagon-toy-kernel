module

public import TriOctagon.Shell
public import Mathlib.Basic.Complex.Basic

/-!
# Face-centred tangent coordinates on the folded shell

Zero relative phase convention. The point map uses an affine axis shift.
Free state vectors use only its linear part. No dynamics are assumed.
-/
@[expose] public section
noncomputable section

namespace TriOctagon.Shell

def dot (x y : Point) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def cross (x y : Point) : Point :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)

def ez : Point := (0,0,1)
def axis : Point := (0,Real.sqrt 3/6,0)
def normal (p : Panel) : Point :=
  match p.val with
  | 0 => (-Real.sqrt 3/2,1/2,0)
  | 1 => (0,-1,0)
  | _ => (Real.sqrt 3/2,1/2,0)

def tangent (p : Panel) : Point := cross ez (normal p)

theorem normal_horizontal (p : Panel) : (normal p).2.2 = 0 := by
  fin_cases p <;> rfl

theorem normal_unit (p : Panel) :
    (normal p).1^2 + (normal p).2.1^2 = 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [normal] <;> linear_combination h/4

theorem normal_pair (p q : Panel) (hne : p ≠ q) :
    dot (normal p) (normal q) = -1/2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> fin_cases q <;> norm_num at hne <;> norm_num [normal, dot] <;>
    linear_combination -h/4

theorem panel_offset (p : Panel) (u z : ℝ) :
    dot (normal p) (panel p u z - axis) = Real.sqrt 3/6 := by
  fin_cases p <;> norm_num [normal, panel, dot, axis] <;> ring

theorem oriented_frame (p : Panel) :
    dot (tangent p) (tangent p) = 1 ∧ dot (tangent p) ez = 0 ∧
    dot (tangent p) (normal p) = 0 ∧ cross (tangent p) ez = normal p := by
  simp [dot, cross, tangent, ez, Prod.ext_iff, normal_horizontal]
  constructor
  · linear_combination normal_unit p
  · ring

def decode (p : Panel) (w : ℂ) : Point :=
  (w.re*(tangent p).1, w.re*(tangent p).2.1, w.im)

def encode (p : Panel) (x : Point) : ℂ := ⟨dot x (tangent p), x.2.2⟩

theorem panel_coordinates (p : Panel) (u z : ℝ) :
    panel p u z - panel p 0 0 = decode p ⟨u,z⟩ := by
  fin_cases p <;> norm_num [panel, decode, tangent, cross, ez, normal, Prod.ext_iff] <;>
    constructor <;> ring

theorem tangent_decode (p : Panel) (w : ℂ) :
    dot (decode p w) (normal p) = 0 := by
  simp [dot, decode, tangent, cross, ez, normal_horizontal]
  ring

theorem encode_decode (p : Panel) (w : ℂ) : encode p (decode p w) = w := by
  apply Complex.ext
  · simp [encode, dot, decode, tangent, cross, ez]
    linear_combination w.re * normal_unit p
  · rfl

theorem decode_dot (p : Panel) (z w : ℂ) :
    dot (decode p z) (decode p w) = z.re*w.re + z.im*w.im := by
  simp [dot, decode, tangent, cross, ez]
  linear_combination z.re * w.re * normal_unit p

theorem triad_isometry (w : Panel → ℂ) :
    ∑ p, dot (decode p (w p)) (decode p (w p)) = ∑ p, Complex.normSq (w p) := by
  simp [decode_dot, Complex.normSq_apply]

theorem ambient_projection (p : Panel) (x : Point) :
    decode p (encode p x) =
      (x.1-dot x (normal p)*(normal p).1, x.2.1-dot x (normal p)*(normal p).2.1, x.2.2) := by
  simp [decode, encode, tangent, dot, cross, ez, normal_horizontal]
  constructor
  · linear_combination x.1 * normal_unit p
  · linear_combination x.2.1 * normal_unit p

theorem decode_encode_iff (p : Panel) (x : Point) :
    decode p (encode p x) = x ↔ dot x (normal p) = 0 := by
  constructor
  · intro h
    exact h ▸ tangent_decode p (encode p x)
  · intro h
    rw [ambient_projection, h]
    simp

/-- Destination p, source q. -/
def transport (p q : Panel) (x : Point) := decode p (encode q x)

theorem transport_decode (p q : Panel) (w : ℂ) :
    transport p q (decode q w) = decode p w := by
  rw [transport, encode_decode]

theorem transport_kills_normal (p q : Panel) : transport p q (normal q) = 0 := by
  have h : encode q (normal q) = 0 := by
    apply Complex.ext
    · simp [encode, dot, tangent, cross, ez]
      ring
    · exact normal_horizontal q
  rw [transport, h]
  simp [decode, Prod.ext_iff]

theorem transport_compose (p q r : Panel) (x : Point) :
    transport p q (transport q r x) = transport p r x := by
  simp [transport, encode_decode]

theorem transport_roundtrip_iff (p q : Panel) (x : Point) :
    transport p q (transport q p x) = x ↔ dot x (normal p) = 0 := by
  rw [transport_compose]
  exact decode_encode_iff p x

def area (p q : Panel) (z w : ℂ) : ℝ :=
  dot (normal p) (cross (decode p z) (transport p q (decode q w)))

theorem signed_area (p q : Panel) (z w : ℂ) :
    area p q z w = z.re*w.im - w.re*z.im := by
  rw [area, transport_decode]
  simp [cross, dot, decode, tangent, ez, normal_horizontal]
  linear_combination (z.re*w.im - w.re*z.im) * normal_unit p

theorem area_triple (w : Panel → ℂ) :
    (area 1 2 (w 1) (w 2), area 2 0 (w 2) (w 0), area 0 1 (w 0) (w 1)) =
      cross ((w 0).re, (w 1).re, (w 2).re) ((w 0).im, (w 1).im, (w 2).im) := by
  simp [signed_area, cross, mul_comm]

/-! The three spatial generators. -/

def turn (x : Point) : Point :=
  (-x.1/2-Real.sqrt 3*x.2.1/2, Real.sqrt 3*x.1/2-x.2.1/2, x.2.2)

def rotateC3 (x : Point) : Point := turn (x - axis) + axis
def reflectVertical (x : Point) : Point := (-x.1,x.2.1,x.2.2)
def reflectHorizontal (x : Point) : Point := (x.1,x.2.1,-x.2.2)

theorem turn_twice (x : Point) :
    turn (turn x) = (-x.1/2+Real.sqrt 3*x.2.1/2, -Real.sqrt 3*x.1/2-x.2.1/2, x.2.2) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp [turn]
  constructor
  · linear_combination -x.1 / 4 * h
  · linear_combination -x.2.1 / 4 * h

theorem turn_three (x : Point) : turn (turn (turn x)) = x := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [turn_twice]
  simp [turn, Prod.ext_iff]
  constructor
  · linear_combination x.1 / 4 * h
  · linear_combination x.2.1 / 4 * h

theorem rotate_three (x : Point) : rotateC3 (rotateC3 (rotateC3 x)) = x := by
  simp [rotateC3, turn_three]

theorem rotate_panel (p : Panel) (u z : ℝ) :
    rotateC3 (panel p u z) = panel (p+1) u z := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [panel, rotateC3, turn, axis, Prod.ext_iff] <;>
    constructor <;> ring_nf <;> norm_num [h] <;> ring

theorem vertical_panel (p : Panel) (u z : ℝ) :
    reflectVertical (panel p u z) = panel (2-p) (-u) z := by
  fin_cases p <;> norm_num [reflectVertical, panel] <;>
    first | ring1 | constructor <;> ring

theorem horizontal_panel (p : Panel) (u z : ℝ) :
    reflectHorizontal (panel p u z) = panel p u (-z) := by
  fin_cases p <;> rfl

theorem vertical_corner (p : Panel) (i : Corner) :
    reflectVertical (atCorner p i) = atCorner (2-p) (3-i) := by
  rw [atCorner, vertical_panel, atCorner]
  fin_cases i <;> norm_num [corner, neg_div]

theorem horizontal_corner (p : Panel) (i : Corner) :
    reflectHorizontal (atCorner p i) = atCorner p (7-i) := by
  rw [atCorner, horizontal_panel, atCorner]
  fin_cases i <;> norm_num [corner, neg_div]

theorem turn_decode (p : Panel) (w : ℂ) :
    turn (decode p w) = decode (p+1) w := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases p <;> norm_num [turn, decode, tangent, cross, ez, normal] <;>
    constructor <;> ring_nf <;> norm_num [h] <;> ring

theorem encode_turn (p : Panel) (x : Point) :
    encode (p+1) (turn x) = encode p x := by
  apply Complex.ext
  · have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    fin_cases p <;> norm_num [turn, encode, dot, tangent, cross, ez, normal] <;>
      ring_nf <;> norm_num [h] <;> ring
  · rfl

theorem vertical_decode (p : Panel) (w : ℂ) :
    reflectVertical (decode p w) = decode (2-p) (-(star w)) := by
  fin_cases p <;> norm_num [reflectVertical, decode, tangent, cross, ez, normal] <;> ring

theorem horizontal_decode (p : Panel) (w : ℂ) :
    reflectHorizontal (decode p w) = decode p (star w) := by
  simp [reflectHorizontal, decode]

/-- Free-vector rotation by k thirds of a turn, with k taken modulo three. -/
def turns (k : Panel) (x : Point) : Point :=
  match k.val with
  | 0 => x
  | 1 => turn x
  | _ => turn (turn x)

theorem turns_decode (p k : Panel) (w : ℂ) :
    turns k (decode p w) = decode (p+k) w := by
  fin_cases k <;> norm_num [turns, turn_decode, add_assoc]

theorem encode_turns (p k : Panel) (x : Point) :
    encode (p+k) (turns k x) = encode p x := by
  fin_cases k
  · simp [turns]
  · exact encode_turn p x
  · have h : (2 : Panel) = 1+1 := rfl
    change encode (p+2) (turn (turn x)) = encode p x
    rw [h, ← add_assoc, encode_turn, encode_turn]

theorem transport_tangent (p q : Panel) (x : Point) (ht : dot x (normal q) = 0) :
    transport p q x = turns (p-q) x := by
  have hx := (decode_encode_iff q x).mpr ht
  calc
    transport p q x = turns (p-q) (decode q (encode q x)) := by
      rw [turns_decode, add_sub_cancel]
      rfl
    _ = turns (p-q) x := congrArg _ hx

theorem projected_rotation (p q : Panel) (x : Point) :
    transport p q x = transport p p (turns (p-q) x) := by
  have h := encode_turns q (p-q) x
  rw [add_sub_cancel] at h
  exact congrArg (decode p) h.symm

end TriOctagon.Shell
