module

public import TriOctagon.OriginsCircles

/-! SRG Origins §5.5. A conditional ring torus from two profiles and a
continuous angular sweep. The chosen axis and radii are hypotheses. -/
@[expose] public section
noncomputable section
namespace TriOctagon.OriginsProbe
open Filter Topology Real


abbrev Pt := ℝ × ℝ × ℝ

def radial (p : Pt) := p.1^2+p.2.1^2
def dSq (p q : Pt) := radial (p-q)+(p.2.2-q.2.2)^2
def mirror (p : Pt) : Pt := (-p.1,p.2.1,p.2.2)
def project (p : Pt) : Pt := (p.1,0,p.2.2)
def turn (v : ℝ) (p : Pt) : Pt :=
  (p.1*cos v-p.2.1*sin v,p.1*sin v+p.2.1*cos v,p.2.2)
def major (a b u : ℝ) := a+b*cos u
def right (a b u : ℝ) : Pt := (major a b u,0,b*sin u)
def left (a b u : ℝ) : Pt := (-major a b u,0,b*sin u)
def point (a b u v : ℝ) : Pt := (major a b u*cos v,major a b u*sin v,b*sin u)

theorem left_sweep (a b u v : ℝ) : turn v (left a b u) = point a b u (v+π) := by
  simp [turn,left,point,cos_add_pi,sin_add_pi]

theorem right_sweep (a b u v : ℝ) : turn v (right a b u) = point a b u v := by
  simp [turn,right,point]

theorem half_turn (p : Pt) : turn π p = (-p.1,-p.2.1,p.2.2) := by
  simp [turn]

theorem mirror_iff (p : Pt) : mirror p = turn π p ↔ p.2.1 = 0 := by
  rcases p with ⟨x,y,z⟩
  simp [half_turn,mirror]
  constructor <;> intro h <;> linarith

theorem half_profiles (a b u : ℝ) :
    mirror (right a b u) = left a b u ∧ turn π (right a b u) = left a b u ∧
    turn π (left a b u) = right a b u := by
  simp [half_turn,mirror,left,right]

theorem turn_preserves (v : ℝ) (p q : Pt) : dSq (turn v p) (turn v q) = dSq p q := by
  simp only [dSq,radial,turn,Prod.fst_sub,Prod.snd_sub]
  linear_combination ((p.1-q.1)^2+(p.2.1-q.2.1)^2) * sin_sq_add_cos_sq v

theorem ratio_preserved (p q r s : Pt) (v : ℝ)
    (h : dSq p q / dSq r s = 1/12) :
    dSq (turn v p) (turn v q) / dSq (turn v r) (turn v s) ≠ -1/12 := by
  rw [turn_preserves,turn_preserves,h]
  norm_num

def OnRing (a b : ℝ) (p : Pt) : Prop :=
  ∃ u ∈ Set.Ico 0 (2*π), ∃ v ∈ Set.Icc 0 (2*π), p = point a b u v

def Swept (profile : ℝ → Pt) (p : Pt) : Prop :=
  ∃ u ∈ Set.Ico 0 (2*π), ∃ v ∈ Set.Icc 0 π, p = turn v (profile u)

theorem two_profiles (a b : ℝ) (p : Pt) :
    OnRing a b p ↔ Swept (right a b) p ∨ Swept (left a b) p := by
  constructor
  · rintro ⟨u,hu,v,⟨hl,hr⟩,rfl⟩
    rcases le_total v π with h|h
    · exact Or.inl ⟨u,hu,v,⟨hl,h⟩,(right_sweep _ _ _ _).symm⟩
    · exact Or.inr ⟨u,hu,v-π,⟨by linarith,by linarith⟩,by rw [left_sweep,sub_add_cancel]⟩
  · rintro (⟨u,hu,v,⟨hl,hr⟩,rfl⟩|⟨u,hu,v,⟨hl,hr⟩,rfl⟩)
    · exact ⟨u,hu,v,⟨hl,by linarith⟩,right_sweep _ _ _ _⟩
    · exact ⟨u,hu,v+π,⟨by linarith,by linarith⟩,left_sweep _ _ _ _⟩

variable {a b : ℝ}

theorem major_bound (hb : 0 < b) (u : ℝ) : a-b ≤ major a b u := by
  unfold major
  nlinarith [neg_one_le_cos u]

theorem disjoint_profiles (ha : b < a) (hb : 0 < b) (u v : ℝ) :
    right a b u ≠ left a b v ∧ 2*b < 2*a := by
  refine ⟨?_,by linarith⟩
  intro h
  have hx : major a b u = -major a b v := congrArg Prod.fst h
  linarith [major_bound (a:=a) hb u,major_bound (a:=a) hb v]

theorem radial_point (a b u v : ℝ) : radial (point a b u v) = major a b u ^2 := by
  unfold radial point
  dsimp only
  linear_combination (major a b u)^2 * sin_sq_add_cos_sq v

theorem ring_equation (ha : b < a) (hb : 0 < b) {p : Pt} (h : OnRing a b p) :
    (√(radial p) - a)^2+p.2.2^2 = b^2 ∧ (a-b)^2 ≤ radial p := by
  rcases h with ⟨u,_,v,_,rfl⟩
  have hl := major_bound (a:=a) hb u
  rw [radial_point,Real.sqrt_sq (by linarith)]
  refine ⟨?_,by nlinarith⟩
  simp only [major,point,add_sub_cancel_left]
  linear_combination b^2 * sin_sq_add_cos_sq u

theorem projection_gap (ha : b < a) (hb : 0 < b) :
    OnRing a b (point a b 0 (π/2)) ∧ project (point a b 0 (π/2)) = 0 ∧
      ¬ OnRing a b 0 := by
  refine ⟨⟨0,⟨le_rfl,by positivity⟩,π/2,⟨by positivity,by linarith [pi_pos]⟩,rfl⟩,
    by simp [project,point],?_⟩
  intro h
  have hh := (ring_equation ha hb h).2
  simp [radial] at hh
  nlinarith [sq_pos_of_pos (sub_pos.mpr ha)]

theorem right_insufficient (ha : b < a) (hb : 0 < b) :
    ∃ p, OnRing a b p ∧ ¬ Swept (right a b) p := by
  refine ⟨point a b 0 (3*π/2),
    ⟨0,⟨le_rfl,by positivity⟩,3*π/2,⟨by positivity,by linarith [pi_pos]⟩,rfl⟩,?_⟩
  rintro ⟨u,_,v,⟨hl,hr⟩,he⟩
  rw [right_sweep] at he
  have hh : major a b 0 * sin (3*π/2) = major a b u * sin v :=
    congrArg (fun p : Pt => p.2.1) he
  have hp : 0 ≤ major a b u := by linarith [major_bound (a:=a) hb u]
  rw [show 3*π/2 = π/2 + π by ring,sin_add_pi,sin_pi_div_two] at hh
  linarith [mul_nonneg hp (sin_nonneg_of_nonneg_of_le_pi hl hr),major_bound (a:=a) hb 0]

end TriOctagon.OriginsProbe
