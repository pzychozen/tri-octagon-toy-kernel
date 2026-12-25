module

public import TriOctagon.ZRead

/-! Strict rational bounds on height, horizontal radius and distance to the origin. -/
@[expose] public section
namespace TriOctagon.ZTable
open Boxes ZInterval ZRead ZSeed ZStep Native

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

-- Unit 10⁻⁵. Each row is (height, radius, distance).
abbrev Range := ℤ × ℤ
def rows (i : Fin 5) : Triple Range :=
  ![((30460,30490),(16930,17600),(34840,35300)),
    ((16734,16788),(10550,10900),(19700,20100)),
    ((-11020,-10750),(15500,16000),(18860,19500)),
    ((-9390,-9260),(13870,14010),(16670,16870)),
    ((13330,13700),(12470,13010),(18250,18900))] i

def strict (x : Box) (p : Range) := p.1*S < x.lo*100000 ∧ x.hi*100000 < p.2*S
def within (z : ℝ) (p : Range) := (p.1:ℝ)/100000 < z ∧ z < (p.2:ℝ)/100000
theorem transfer {x : Box} {p : Range} {z : ℝ} (hx : In x z) (h : strict x p) : within z p := by
  have h₁ : (p.1:ℝ)*S < x.lo*100000 := by exact_mod_cast h.1
  have h₂ : (x.hi:ℝ)*100000 < p.2*S := by exact_mod_cast h.2
  constructor <;> apply lt_of_mul_lt_mul_right _ positive.le <;> linarith [hx.1,hx.2]

def radiusSq (b : Triple Box) := plus (sq b.1) (sq b.2.1)
def distanceSq (b : Triple Box) := plus (radiusSq b) (sq b.2.2)
def Good (b : Triple Box) (r : Triple Range) :=
  0 ≤ (radiusSq b).lo ∧ 0 ≤ (distanceSq b).lo ∧ strict b.2.2 r.1 ∧
  strict (root (radiusSq b)) r.2.1 ∧ strict (root (distanceSq b)) r.2.2
instance (b : Triple Box) (r : Triple Range) : Decidable (Good b r) := by
  unfold Good strict
  infer_instance

theorem certificate (i : Fin 5) : Good (reading i) (rows i) := by
  fin_cases i <;> decide +kernel

noncomputable def radius (z : Triple ℝ) := Real.sqrt (z.1^2 + z.2.1^2)
noncomputable def distance (z : Triple ℝ) := Real.sqrt (z.1^2 + z.2.1^2 + z.2.2^2)
def Table (i : Fin 5) (z : Triple ℝ) :=
  within z.2.2 (rows i).1 ∧ within (radius z) (rows i).2.1 ∧ within (distance z) (rows i).2.2

theorem bounds {i : Fin 5} {z : Triple ℝ} (hz : Inside (reading i) z) : Table i z := by
  obtain ⟨ha,hb,hw,hr,hd⟩ := certificate i
  have h := hz.1.pow2.add hz.2.1.pow2
  exact ⟨transfer hz.2.2 hw, transfer (radical h ha) hr,
    transfer (radical (h.add hz.2.2.pow2) hb) hd⟩

theorem four_updates {e g l : ℝ} {k : Wells 3} (p : Config e g l k)
    {q : State 3} (hq : Near q) (i : Fin 5) :
    Table i (observation i ((step e g l k)^[i.val] q)) :=
  bounds (uniform p hq i)

end TriOctagon.ZTable
