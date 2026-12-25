module

public import TriOctagon.Crystal
public import TriOctagon.Shell
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Signed crystal and zero-state distance symmetries

Three radial kinds are apex, even ring, odd ring. An odd ring point
is opposite an even direction. The second coordinate records the lower
layer. The third coordinate indexes directions from −Y in 120° steps.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.CrystalGroup

open Crystal (XY sqrt_two_sq sqrt_three_sq)

abbrev Node := Fin 3 × Bool × Fin 3
abbrev Motion := Fin 3 × Bool × Bool
def radius := Real.sqrt 3 / 6
def ringRadius := (2 - Real.sqrt 2)/4
def ringHeight := (Real.sqrt 2 - 1)/2

def radial (k : Fin 3) :=
  if k = 0 then radius else if k = 1 then ringRadius else -ringRadius

def altitude (k : Fin 3) (b : Bool) : ℝ :=
  (if b then -1 else 1) * (if k = 0 then 1/2 else ringHeight)

def normal (i : Fin 3) : XY :=
  match i.val with
  | 0 => (0,-1)
  | 1 => (Real.sqrt 3/2,1/2)
  | _ => (-Real.sqrt 3/2,1/2)

def axisPoint (a : ℝ) (i : Fin 3) : XY := (a*(normal i).1, a*(normal i).2)

def vertex (t : ℝ) (v : Node) : Shell.Point :=
  let p := axisPoint (radial v.1) v.2.2
  let q := if v.2.1 then Crystal.twist (t/radius) p else p
  (q.1, q.2, altitude v.1 v.2.1)

def apex (b : Bool) (i : Fin 3) : Node := (0,b,i)

def rotate (a : ℝ) (p : XY) : XY :=
  (Real.cos a * p.1 - Real.sin a * p.2, Real.sin a * p.1 + Real.cos a * p.2)

theorem polar (q : ℝ) (p : XY) :
    Crystal.twist q p = Real.sqrt (1+q^2) • rotate (-Real.arctan q) p := by
  have hp : Real.sqrt (1+q^2) ≠ 0 := by positivity
  apply Prod.ext <;> simp [Crystal.twist,rotate,Real.cos_arctan,Real.sin_arctan] <;>
    field_simp
  ring

theorem upper_fixed (t : ℝ) (k i : Fin 3) :
    vertex t (k,false,i) = vertex 0 (k,false,i) := rfl

theorem edge_registration (t : ℝ) (i : Fin 3) :
    let p := vertex t (apex true i)
    let n := normal i
    p.1*n.1+p.2.1*n.2 = radius ∧ -p.1*n.2+p.2.1*n.1 = -t ∧ p.2.2 = -1/2 := by
  have unit : (normal i).1^2 + (normal i).2^2 = 1 := by
    fin_cases i <;> norm_num [normal] <;> linear_combination sqrt_three_sq/4
  have hr : radius ≠ 0 := by unfold radius; positivity
  simp only [vertex,apex,axisPoint,radial,altitude,Crystal.twist,↓reduceIte]
  refine ⟨?_, ?_, by ring⟩
  · linear_combination radius * unit
  · have h : (t/radius)*radius = t := div_mul_cancel₀ _ hr
    linear_combination (-t/radius*radius)*unit - h

def shift (g : Motion) (i : Fin 3) := if g.2.1 then g.1-i else g.1+i
def move (g : Motion) (v : Node) : Node := (v.1, xor v.2.1 g.2.2, shift g v.2.2)
def mirror : Motion := (0,true,false)

theorem signed_reflection (t : ℝ) (v : Node) :
    let p := vertex t v
    vertex (-t) (move mirror v) = (-p.1,p.2.1,p.2.2) := by
  obtain ⟨k,b,i⟩ := v
  have hh : normal (shift mirror i) = (-(normal i).1,(normal i).2) := by
    fin_cases i
    · change ((0:ℝ),(-1:ℝ)) = (-0,-1)
      simp
    · change (-Real.sqrt 3/2,(1:ℝ)/2) = (-(Real.sqrt 3/2),1/2)
      exact Prod.ext (by dsimp; ring) rfl
    · change (Real.sqrt 3/2,(1:ℝ)/2) = (-(-Real.sqrt 3/2),1/2)
      exact Prod.ext (by dsimp; ring) rfl
  cases b <;>
    norm_num [vertex,move,axisPoint,hh,Crystal.twist,show mirror.2.2 = false from rfl]
  constructor <;> ring

def distance (x y : Node) := Shell.distanceSq (vertex 0 x) (vertex 0 y)
def IsMotion (f : Node → Node) := ∀ x y, distance (f x) (f y) = distance x y

theorem distance_formula (k l i j : Fin 3) (b c : Bool) :
    distance (k,b,i) (l,c,j) = radial k ^ 2 + radial l ^ 2 +
      (if i = j then -2 else 1)*radial k*radial l +
      (altitude k b - altitude l c)^2 := by
  have h (a d : ℝ) :
      ((axisPoint a i).1 - (axisPoint d j).1)^2 +
      ((axisPoint a i).2 - (axisPoint d j).2)^2 =
      a^2 + d^2 + (if i = j then -2 else 1)*a*d := by
    fin_cases i <;> fin_cases j <;> norm_num [axisPoint,normal] <;>
      ring_nf <;> rw [sqrt_three_sq] <;> ring
  cases b <;> cases c <;>
    simp only [distance,Shell.distanceSq,vertex,Crystal.twist,↓reduceIte,
      Bool.false_eq_true,zero_div, zero_mul, add_zero, sub_zero,h]

theorem action_preserves (g : Motion) : IsMotion (move g) := by
  rintro ⟨k,b,i⟩ ⟨l,c,j⟩
  have hs : shift g i = shift g j ↔ i = j := by
    unfold shift
    split <;> simp
  simp only [move,distance_formula,hs]
  cases b <;> cases c <;> cases e : g.2.2 <;> by_cases hk : k = 0 <;> by_cases hl : l = 0 <;>
    simp [altitude,hk,hl] <;> ring

theorem radius_bounds : 0 < radius ∧ radius < 1/3 := by
  unfold radius
  constructor <;> nlinarith [sqrt_three_sq,Real.sqrt_nonneg 3]

theorem ring_bounds : 0 < ringRadius ∧ ringRadius < 1/6 ∧
    0 < ringHeight ∧ ringHeight < 1/4 := by
  unfold ringRadius ringHeight
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [Shell.sqrt2_bounds.1,Shell.sqrt2_bounds.2]

private theorem radial_bounds (k : Fin 3) : |radial k| ≤ 1/3 ∧ (k ≠ 0 → |radial k| ≤ 1/6) := by
  obtain ⟨lo,hi,_,_⟩ := ring_bounds
  obtain ⟨hp,hq⟩ := radius_bounds
  fin_cases k <;> norm_num [radial, abs_of_pos hp, abs_of_pos lo] <;>
    first | linarith | constructor <;> linarith

private theorem alt_bounds (k : Fin 3) (b : Bool) :
    |altitude k b| ≤ 1/2 ∧ (k ≠ 0 → |altitude k b| ≤ 1/4) := by
  obtain ⟨_,_,lo,hi⟩ := ring_bounds
  fin_cases k <;> cases b <;> norm_num [altitude, abs_of_pos lo] <;>
    constructor <;> linarith

private theorem near_ring (k l i j : Fin 3) (b c : Bool) (hk : k ≠ 0) :
    distance (k,b,i) (l,c,j) < 1 := by
  rw [distance_formula]
  have hr := (radial_bounds k).2 hk
  have hs := (radial_bounds l).1
  have ha := (alt_bounds k b).2 hk
  have hb := (alt_bounds l c).1
  have h₁ : (|radial k| + |radial l|)^2 ≤ (1/2:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : |altitude k b - altitude l c|^2 ≤ (3/4:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) ((abs_sub _ _).trans (by linarith)) _
  rw [sq_abs] at h₂
  rw [add_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at h₁
  have hc := le_abs_self (radial k * radial l)
  have hd := neg_le_abs (radial k * radial l)
  split <;> linarith

theorem apex_distance (b c : Bool) (i j : Fin 3) :
    distance (apex b i) (apex c j) =
      (if b = c then (0:ℝ) else 1) + (if i = j then 0 else 1/4) := by
  rw [apex,apex,distance_formula]
  cases b <;> cases c <;> by_cases he : i = j <;>
    norm_num [radial,radius,altitude,he] <;> first | ring1 | linear_combination sqrt_three_sq/12

theorem preserves_apex {f : Node → Node} (hf : IsMotion f) (b : Bool) (i : Fin 3) :
    (f (apex b i)).1 = 0 := by
  have hm := hf (apex b i) (apex (!b) i)
  rw [apex_distance] at hm
  have h : b ≠ !b := by cases b <;> decide
  rw [ite_eq_right h, ite_eq_left rfl, add_zero] at hm
  generalize f (apex b i) = x at hm ⊢
  generalize f (apex (!b) i) = y at hm
  obtain ⟨k,c,j⟩ := x
  obtain ⟨l,d,m⟩ := y
  by_contra hn
  exact (near_ring k l j m c d hn).ne hm

private theorem apex_codes {f : Node → Node} (hf : IsMotion f) (b c : Bool) (i j : Fin 3) :
    ((f (apex b i)).2.1 = (f (apex c j)).2.1 ↔ b = c) ∧
    ((f (apex b i)).2.2 = (f (apex c j)).2.2 ↔ i = j) := by
  have h (a : Bool) (k : Fin 3) : f (apex a k) =
      apex (f (apex a k)).2.1 (f (apex a k)).2.2 :=
    Prod.ext (preserves_apex hf a k) rfl
  have e := hf (apex b i) (apex c j)
  change distance (f _) (f _) = distance _ _ at e
  conv at e => lhs; arg 1; rw [h b i]
  conv at e => lhs; arg 2; rw [h c j]
  rw [apex_distance,apex_distance] at e
  split_ifs at e <;> norm_num at e
  all_goals tauto

theorem apex_action {f : Node → Node} (hf : IsMotion f) :
    ∃ g, ∀ b i, f (apex b i) = move g (apex b i) := by
  let a := fun i => (f (apex false i)).2.2
  let z := (f (apex false 0)).2.1
  have hi : Function.Injective a := fun i j => (apex_codes hf false false i j).2.mp
  have all : ∀ x y w : Fin 3, x ≠ y → y ≠ w → x ≠ w →
      ∃ r : Bool, shift (x,r,false) 0 = x ∧ shift (x,r,false) 1 = y ∧
        shift (x,r,false) 2 = w := by decide
  obtain ⟨r,h₀,h₁,h₂⟩ := all (a 0) (a 1) (a 2) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide))
  refine ⟨(a 0,r,z), ?_⟩
  intro b i
  refine Prod.ext (preserves_apex hf b i) (Prod.ext ?_ ?_)
  · change _ = xor b z
    have e : (f (apex b i)).2.1 = z ↔ b = false := (apex_codes hf b false i 0).1
    have rule : ∀ a u v : Bool, (a = u ↔ v = false) → a = xor v u := by decide
    exact rule _ _ _ e
  · have e : (f (apex b i)).2.2 = a i := (apex_codes hf b false i i).2.mpr rfl
    rw [e]
    change a i = shift (a 0,r,false) i
    fin_cases i
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm

private theorem height_code (k l : Fin 3) (b c : Bool)
    (h : altitude k b = altitude l c) : b = c ∧ (k = 0 ↔ l = 0) := by
  have lo := ring_bounds.2.2.1
  have hi := ring_bounds.2.2.2
  cases b <;> cases c <;> by_cases a : k = 0 <;> by_cases d : l = 0 <;>
    norm_num [altitude,a,d] at h
  all_goals first | tauto | exfalso; linarith

theorem anchor_separation {x y : Node}
    (he : ∀ b i, distance x (apex b i) = distance y (apex b i)) : x = y := by
  obtain ⟨k,b,i⟩ := x
  obtain ⟨l,c,j⟩ := y
  have h := he false i
  have h' := he true i
  simp only [apex,distance_formula,show altitude 0 false = 1/2 by norm_num [altitude],
    show altitude 0 true = -1/2 by norm_num [altitude],show radial 0 = radius from rfl,↓reduceIte] at h h'
  have ha : altitude k b = altitude l c := by linarith
  obtain ⟨rfl,heq⟩ := height_code k l b c ha
  rw [ha] at h
  have hsq : radial k ^ 2 = radial l ^ 2 := by
    unfold radial
    split_ifs <;> simp_all only [neg_sq] <;> tauto
  rw [hsq] at h
  have ha' : -2*radial k = (if j = i then -2 else 1)*radial l := by
    apply (mul_left_inj' radius_bounds.1.ne').mp
    linarith
  have hj : j = i := by
    by_contra hn
    rw [ite_eq_right hn] at ha'
    have hnz : radial l ≠ 0 := by
      unfold radial
      split_ifs <;> linarith [ring_bounds.1,radius_bounds.1]
    nlinarith [sq_pos_of_ne_zero hnz,congrArg (fun a : ℝ => a^2) ha']
  rw [hj,ite_eq_left rfl] at ha'
  have hk : k = l := by
    have hr : ringRadius < radius := by
      unfold radius
      have hu : (1:ℝ) < Real.sqrt 3 := by nlinarith [sqrt_three_sq,Real.sqrt_nonneg 3]
      linarith [ring_bounds.2.1]
    fin_cases k <;> fin_cases l <;> norm_num [radial] at ha' ⊢ <;>
      linarith [ring_bounds.1]
  rw [hk,hj]

theorem full_group (f : Node → Node) :
    IsMotion f ↔ ∃ g, f = move g := by
  constructor
  · intro hf
    obtain ⟨g,hg⟩ := apex_action hf
    refine ⟨g,?_⟩
    funext x
    apply anchor_separation
    intro b i
    have all : ∀ g : Motion, ∀ b : Bool, ∀ i : Fin 3,
        ∃ c : Bool, ∃ j : Fin 3, move g (apex c j) = apex b i := by decide
    obtain ⟨c,j,hj⟩ := all g b i
    rw [← hj, action_preserves, ← hg, hf]
  · rintro ⟨g,rfl⟩
    exact action_preserves g

theorem distinct_motions : Function.Injective move := by
  have sep : ∀ g h : Motion, move g (apex false 0) = move h (apex false 0) →
      move g (apex false 1) = move h (apex false 1) → g = h := by decide
  intro g h he
  exact sep g h (congrFun he _) (congrFun he _)

theorem bijective (g : Motion) : Function.Bijective (move g) := by
  have inv : ∀ g : Motion, ∃ h : Motion, ∀ x : Node, move h (move g x) = x := by decide
  obtain ⟨h,he⟩ := inv g
  exact Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (g := move h) he)

/-- Source labels 0–5 and 6–11 are ring blocks, 12–14 and 15–17 are tips. -/
def decode (n : ℕ) : Node :=
  if n < 12 then (if n%2 = 0 then 1 else 2,decide (6 ≤ n),⟨(2*n)%3,Nat.mod_lt _ (by decide)⟩)
  else (0,decide (15 ≤ n),⟨n%3,Nat.mod_lt _ (by decide)⟩)

def encode (v : Node) : ℕ :=
  if v.1 = 0 then 12 + (if v.2.1 then 3 else 0) + v.2.2.val
  else (if v.2.1 then 6 else 0) + (2*v.2.2.val + if v.1 = 1 then 0 else 3)%6

theorem labels_exact :
    (∀ i : Fin 18, encode (decode i.val) = i.val) ∧
    (∀ v : Node, encode v < 18 ∧ decode (encode v) = v) := by decide

abbrev Face := ℕ × ℕ × ℕ

def plus : List Face :=
  [(0,1,8),(0,8,7),(1,2,9),(1,9,8),(2,3,10),(2,10,9),
   (3,4,11),(3,11,10),(4,5,6),(4,6,11),(5,0,7),(5,7,6),
   (5,0,12),(0,1,12),(1,2,13),(2,3,13),(3,4,14),(4,5,14),
   (11,6,15),(6,7,15),(7,8,16),(8,9,16),(9,10,17),(10,11,17)]

def minus : List Face :=
  [(0,5,10),(0,10,11),(5,4,9),(5,9,10),(4,3,8),(4,8,9),
   (3,2,7),(3,7,8),(2,1,6),(2,6,7),(1,0,11),(1,11,6),
   (1,0,12),(0,5,12),(5,4,14),(4,3,14),(3,2,13),(2,1,13),
   (7,6,15),(6,11,15),(11,10,17),(10,9,17),(9,8,16),(8,7,16)]

def transform (f : Node → Node) (d : Face) : Face :=
  let m := fun i => encode (f (decode i))
  (m d.1, m d.2.1, m d.2.2)

theorem mirrored_faces : plus.map (transform (move mirror)) = minus := by decide

/-- Sort the three vertices, retaining incidence and forgetting winding. -/
def sorted (d : Face) : Face :=
  let (x,y,z) := d
  let a := min x (min y z)
  let c := max x (max y z)
  (a,x+y+z-a-c,c)

def mesh (hand : Bool) (f : Node → Node) :=
  ((if hand then plus else minus).map (fun d => sorted (transform f d))).toFinset

theorem different_complexes :
    (0,1,8) ∈ mesh true id ∧ (0,1,8) ∉ mesh false id := by decide

set_option maxHeartbeats 4000000 in
theorem preserves_faces (hand : Bool) (g : Motion) :
    mesh hand (move g) = mesh hand id ↔ g.2.1 = g.2.2 := by
  obtain ⟨i,b,c⟩ := g
  cases hand <;> fin_cases i <;> cases b <;> cases c <;> decide

theorem complex_group (hand : Bool) (f : Node → Node) :
    (IsMotion f ∧ mesh hand f = mesh hand id) ↔ ∃ g, f = move g ∧ g.2.1 = g.2.2 := by
  rw [full_group]
  constructor
  · rintro ⟨⟨g,rfl⟩,he⟩
    exact ⟨g,rfl,(preserves_faces hand g).mp he⟩
  · rintro ⟨g,rfl,he⟩
    exact ⟨⟨g,rfl⟩,(preserves_faces hand g).mpr he⟩

theorem group_sizes :
    Fintype.card Motion = 12 ∧
    (Finset.univ.filter (fun g : Motion => g.2.1 = g.2.2)).card = 6 := by decide

end TriOctagon.CrystalGroup
