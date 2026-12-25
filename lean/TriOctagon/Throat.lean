module

public import TriOctagon.CrystalGroup

/-! The signed shoelace area from the shifted S and D sections. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Central
open Crystal

def det (p q : XY) := p.1*q.2-p.2*q.1
def next (b : Bool) (p : XY) : XY :=
  (p.1/2-hand b*Real.sqrt 3/2*p.2,hand b*Real.sqrt 3/2*p.1+p.2/2)

theorem next_det (b : Bool) (p q : XY) : det (next b p) (next b q) = det p q := by
  cases b <;> simp [det,next,hand] <;>
    linear_combination (p.1*q.2-p.2*q.1)/4*sqrt_three_sq

theorem next_six (b : Bool) (p : XY) : (next b)^[6] p = p := by
  have ht (q : XY) : next b (next b (next b q)) = -q := by
    cases b <;> simp [next,hand,Prod.ext_iff] <;> constructor
    · linear_combination (-3*q.1-Real.sqrt 3*q.2)/8*sqrt_three_sq
    · linear_combination (-3*q.2+Real.sqrt 3*q.1)/8*sqrt_three_sq
    · linear_combination (-3*q.1+Real.sqrt 3*q.2)/8*sqrt_three_sq
    · linear_combination (-3*q.2-Real.sqrt 3*q.1)/8*sqrt_three_sq
  change next b (next b (next b (next b (next b (next b p))))) = p
  rw [ht,ht,neg_neg]

def wedge (b : Bool) (l q : ℝ) (i : ℕ) :=
  let S := (next b)^[i] (orbitS b l q)
  let D := (next b)^[i] (orbitD b l q)
  hand b*(det S D + det D (next b S))

/-- Six wedges, each joining S_i to D_i and D_i to S_(i+1). -/
def sectionArea (b : Bool) (a l q : ℝ) :=
  a^2/2 * ∑ i ∈ Finset.range 6, wedge b l q i

theorem wedge_eq (b : Bool) (l q : ℝ) (i : ℕ) : wedge b l q i = wedge b l q 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    simp only [wedge,Function.iterate_succ_apply',next_det]

theorem first_det (b : Bool) (l q : ℝ) :
    hand b * det (orbitS b l q) (orbitD b l q) =
      Real.sqrt 3/2*l^2*(1+q^2) + l*(1-l)*q := by
  cases b <;> simp [det,orbitS,orbitD,sliceFactor,hand] <;> ring

theorem second_det (b : Bool) (l q : ℝ) :
    hand b * det (orbitD b l q) (next b (orbitS b l q)) =
      Real.sqrt 3/2*(1-l)^2 + l*(1-l)*q := by
  cases b <;> simp [det,next,orbitS,orbitD,sliceFactor,hand] <;>
    linear_combination (l*(1-l)*q/2 + Real.sqrt 3*l^2*(1+q^2)/8) * sqrt_three_sq

theorem positive_wedges {l q : ℝ} (hl : 0 < l) (hr : l < 1) (hq : 0 ≤ q) (b : Bool) :
    0 < hand b * det (orbitS b l q) (orbitD b l q) ∧
    0 < hand b * det (orbitD b l q) (next b (orbitS b l q)) := by
  have hh := sub_pos.mpr hr
  rw [first_det,second_det]
  constructor <;> positivity

def base (a : ℝ) := 3*Real.sqrt 3*a^2/2
def p (q : ℝ) := 1-2*q/Real.sqrt 3
def D (q : ℝ) := 2*p q+q^2
def depth (q : ℝ) := p q/D q
def complement (b : Bool) (a l q : ℝ) := Real.sqrt 3/4-sectionArea b a l q

theorem area_identity (b : Bool) (a l q : ℝ) :
    sectionArea b a l q = base a * (1-2*p q*l+D q*l^2) := by
  have hw : ∑ i ∈ Finset.range 6, wedge b l q i = 6 * wedge b l q 0 := by
    rw [Finset.sum_congr rfl (fun i _ => wedge_eq b l q i)]
    simp
  rw [sectionArea,hw]
  simp only [wedge,Function.iterate_zero_apply,mul_add (hand b),first_det,second_det]
  unfold base D p
  field_simp
  ring

theorem p_bounds {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ Real.sqrt 3*Shell.side) :
    0 < p q ∧ p q ≤ 1 := by
  unfold p
  have hs : Shell.side < 1/2 := by unfold Shell.side; linarith [Shell.sqrt2_bounds.2]
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [show 0 < Real.sqrt 3 by positivity]
  · exact sub_le_self _ (by positivity)

theorem actual_twist {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ Shell.side/2) :
    0 ≤ t/CrystalGroup.radius ∧ t/CrystalGroup.radius ≤ Real.sqrt 3*Shell.side := by
  unfold CrystalGroup.radius
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [congrArg (fun x : ℝ => x*Shell.side) sqrt_three_sq]

theorem throat {a q : ℝ} (ha : 0 < a) (hl : 0 ≤ q) (hu : q ≤ Real.sqrt 3*Shell.side)
    (b : Bool) :
    depth q ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < base a/2 ∧
    base a/2 ≤ sectionArea b a (depth q) q ∧
    sectionArea b a (depth q) q = base a*(1-(p q)^2/D q) ∧
    ∀ l : ℝ, l ≠ depth q → sectionArea b a (depth q) q < sectionArea b a l q ∧
      complement b a l q < complement b a (depth q) q := by
  obtain ⟨hp,hp'⟩ := p_bounds hl hu
  have hd : p q < D q := by unfold D; nlinarith [sq_nonneg q]
  have hd' : 0 < D q := hp.trans hd
  have hb : 0 < base a := by unfold base; positivity
  have he : sectionArea b a (depth q) q = base a*(1-(p q)^2/D q) := by
    rw [area_identity,depth]
    field_simp
    ring
  refine ⟨⟨div_pos hp hd',(div_lt_one hd').mpr hd⟩,by positivity,?_,he,?_⟩
  · have h2 : 2*(p q)^2 ≤ D q := by unfold D; nlinarith [sq_nonneg q]
    have h3 : (p q)^2/D q ≤ 1/2 := by rw [div_le_iff₀ hd']; linarith
    rw [he]
    nlinarith
  · intro l hn
    have he' : sectionArea b a l q - sectionArea b a (depth q) q =
        base a*D q*(l-depth q)^2 := by
      rw [he,area_identity,depth]
      field_simp
      ring
    have hs : 0 < (l-depth q)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    have hh : sectionArea b a (depth q) q < sectionArea b a l q :=
      sub_pos.mp (he'.symm ▸ mul_pos (mul_pos hb hd') hs)
    exact ⟨hh,sub_lt_sub_left hh _⟩

theorem throat_height (h : ℝ) {q : ℝ} (hl : 0 ≤ q) (hu : q ≤ Real.sqrt 3*Shell.side) :
    h*(1-2*depth q) = h*q^2/D q := by
  have hh : 0 < D q := by unfold D; nlinarith [(p_bounds hl hu).1,sq_nonneg q]
  rw [depth]
  field_simp
  unfold D
  ring

end TriOctagon.Central
