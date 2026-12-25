module

public import TriOctagon.ZTable

/-! PLUS, zero twist, identity placement. Consecutive section vertices come from
the actual sloping edges of the triangular panels. -/
@[expose] public section
namespace TriOctagon.ZBand
open ZSeed ZRead

abbrev XY := ℝ × ℝ
abbrev Point := Triple ℝ
noncomputable section

-- e_i, i = 0,...,5, starting at the downward vertical.
def ray (i : Fin 6) : XY :=
  ![(0,-1),(sqrtThree/2,-(1/2)),(sqrtThree/2,1/2),
    (0,1),(-(sqrtThree/2),1/2),(-(sqrtThree/2),-(1/2))] i
def eta (z : ℝ) := (1-z/h)/2
def vertex (i j : Fin 6) (z : ℝ) : XY :=
  let t := eta z
  ((1-t)*a*(ray i).1 + t*a*(ray (i+j)).1,
   (1-t)*a*(ray i).2 + t*a*(ray (i+j)).2)

def Triangle (z : Point) (p q : XY) :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧
    z.1 = u*p.1 + v*q.1 ∧ z.2.1 = u*p.2 + v*q.2
def band : Set Point := {z | -h ≤ z.2.2 ∧ z.2.2 ≤ h ∧ ∃ i : Fin 6,
    Triangle z (vertex i 1 z.2.2) (vertex i 2 z.2.2) ∨
    Triangle z (vertex i 2 z.2.2) (vertex (i+1) 1 z.2.2)}

def proj (p q : XY) := p.1*q.1 + p.2*q.2
def xy (z : Point) : XY := (z.1,z.2.1)
theorem below {z : Point} {p q f : XY} {b : ℝ} (ht : Triangle z p q) (hb : 0 ≤ b)
    (hp : proj f p ≤ b) (hq : proj f q ≤ b) : proj f (xy z) ≤ b := by
  obtain ⟨u,v,hu,hv,hs,hx,hy⟩ := ht
  calc
    _ = u*proj f p + v*proj f q := by simp only [proj,xy,hx,hy]; ring
    _ ≤ u*b + v*b := add_le_add (mul_le_mul_of_nonneg_left hp hu) (mul_le_mul_of_nonneg_left hq hv)
    _ ≤ b := by nlinarith [mul_le_mul_of_nonneg_right hs hb]

theorem separate {z : Point} {f : XY} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ i : Fin 6, proj f (vertex i 1 z.2.2) ≤ b ∧ proj f (vertex i 2 z.2.2) ≤ b)
    (hz : b < proj f (xy z)) : z ∉ band := by
  rintro ⟨_,_,i,ht|ht⟩
  · exact hz.not_ge (below ht hb (hv i).1 (hv i).2)
  · exact hz.not_ge (below ht hb (hv i).2 (hv (i+1)).1)

def det (p q : XY) := p.1*q.2 - p.2*q.1
def left (z : Point) := vertex 1 2 z.2.2
def right (z : Point) := vertex 2 1 z.2.2
def openSlice : Set Point := {z | -h < z.2.2 ∧ z.2.2 < h ∧
  0 < det (xy z) (right z) ∧ 0 < det (left z) (xy z) ∧
  det (xy z) (right z) + det (left z) (xy z) < det (left z) (right z)}

theorem slice_open : IsOpen openSlice := by
  have hl : Continuous left := by unfold left vertex eta; fun_prop
  have hr : Continuous right := by unfold right vertex eta; fun_prop
  have hd {p q : Point → XY} (hp : Continuous p) (hq : Continuous q) :
      Continuous (fun z => det (p z) (q z)) := by unfold det; fun_prop
  have hx : Continuous xy := by unfold xy; fun_prop
  exact (isOpen_lt continuous_const continuous_snd.snd).inter
    ((isOpen_lt continuous_snd.snd continuous_const).inter
      ((isOpen_lt continuous_const (hd hx hr)).inter
        ((isOpen_lt continuous_const (hd hl hx)).inter
          (isOpen_lt ((hd hx hr).add (hd hl hx)) (hd hl hr)))))

theorem inside {z : Point} (hz : z ∈ openSlice) : z ∈ interior band := by
  refine interior_maximal ?_ slice_open hz
  rintro y ⟨ha,hb,hc,hd,he⟩
  have hp := (add_pos hc hd).trans he
  refine ⟨ha.le,hb.le,1,Or.inr ?_⟩
  change Triangle y (left y) (right y)
  refine ⟨_,_,(div_pos hc hp).le,(div_pos hd hp).le,?_,?_,?_⟩
  · rw [← add_div,div_le_iff₀ hp,one_mul]
    exact he.le
  all_goals
    field_simp
    simp only [det,xy]
    ring

end
end TriOctagon.ZBand
