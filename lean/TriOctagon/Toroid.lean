module

public import TriOctagon.Transport
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! Full toroidal images, including their signed meridian sheets,
and the distinct containment question for closed spindle bodies. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Toroid
open Shell (Point)

def chart (a r θ φ : ℝ) : Point :=
  ((a*r+r*Real.cos θ)*Real.cos φ,(a*r+r*Real.cos θ)*Real.sin φ,r*Real.sin θ)

def image (a r : ℝ) : Set Point := {p | ∃ θ φ, chart a r θ φ = p}

theorem polar_iff (u x y : ℝ) :
    (∃ φ, u*Real.cos φ = x ∧ u*Real.sin φ = y) ↔ x^2+y^2 = u^2 := by
  constructor
  · rintro ⟨φ,rfl,rfl⟩
    linear_combination u^2 * Real.sin_sq_add_cos_sq φ
  · intro h
    by_cases hu : u = 0
    · subst u
      refine ⟨0,?_,?_⟩ <;> simp <;> nlinarith [sq_nonneg x,sq_nonneg y]
    let z : ℂ := ⟨x/u,y/u⟩
    have hz : ‖z‖ = 1 := by
      have h2 : ‖z‖^2 = 1 := by
        rw [Complex.sq_norm,Complex.normSq_mk]
        field_simp
        exact h
      nlinarith [norm_nonneg z]
    have hc := Complex.norm_mul_cos_arg z
    have hs := Complex.norm_mul_sin_arg z
    rw [hz,one_mul] at hc hs
    refine ⟨z.arg,?_,?_⟩
    · rw [hc]; exact mul_div_cancel₀ _ hu
    · rw [hs]; exact mul_div_cancel₀ _ hu

theorem image_iff (a r : ℝ) (p : Point) :
    p ∈ image a r ↔ ∃ u, p.1^2+p.2.1^2 = u^2 ∧ (u-a*r)^2+p.2.2^2 = r^2 := by
  constructor
  · rintro ⟨θ,φ,rfl⟩
    refine ⟨a*r+r*Real.cos θ,(polar_iff _ _ _).mp ⟨φ,rfl,rfl⟩,?_⟩
    exact (polar_iff _ _ _).mp ⟨θ,by ring,rfl⟩
  · rintro ⟨u,hu,hz⟩
    obtain ⟨θ,hc,hs⟩ := (polar_iff _ _ _).mpr hz
    obtain ⟨φ,h1,h2⟩ := (polar_iff _ _ _).mpr hu
    exact ⟨θ,φ,by unfold chart; rw [hc,hs,add_sub_cancel,h1,h2]⟩

def circles (d r R : ℝ) := ∃ x z : ℝ, x^2+z^2=r^2 ∧ (x-d)^2+z^2=R^2

theorem circles_iff {r R d : ℝ} (hr : 0 < r) (hR : r < R) (hd : 0 < d) :
    circles d r R ↔ R-r ≤ d ∧ d ≤ R+r := by
  constructor
  · rintro ⟨x,z,h1,h2⟩
    have hl : -r ≤ x := by nlinarith [sq_nonneg z]
    have hu : x ≤ r := by nlinarith [sq_nonneg z]
    have ha : R^2 ≤ (d+r)^2 := by nlinarith
    have hb : (d-r)^2 ≤ R^2 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨hl,hu⟩
    let x := (d^2+r^2-R^2)/(2*d)
    have hlo : -r ≤ x := by unfold x; rw [le_div_iff₀ (by positivity)]; nlinarith
    have hup : x ≤ r := by
      unfold x
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ R-d+r by linarith) (show 0 ≤ R+d-r by linarith)]
    have hs := Real.sq_sqrt (show 0 ≤ r^2-x^2 by nlinarith)
    have hx : x*(2*d) = d^2+r^2-R^2 := div_mul_cancel₀ _ (by positivity)
    exact ⟨x,Real.sqrt (r^2-x^2),by linarith,by nlinarith⟩

theorem image_branches (a r R : ℝ) :
    (image a r ∩ image a R).Nonempty ↔ circles (a*(R-r)) r R ∨ circles (a*(R+r)) r R := by
  constructor
  · rintro ⟨p,h1,h2⟩
    obtain ⟨u,hu,ha⟩ := (image_iff _ _ _).mp h1
    obtain ⟨v,hv,hb⟩ := (image_iff _ _ _).mp h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hu.symm.trans hv) with h|h
    · exact Or.inl ⟨u-a*r,p.2.2,ha,by rw [h,show v-a*r-a*(R-r)=v-a*R by ring]; exact hb⟩
    · refine Or.inr ⟨-(u-a*r),p.2.2,by rw [neg_sq]; exact ha,?_⟩
      rw [h,show -(-v-a*r)-a*(R+r)=v-a*R by ring]
      exact hb
  · rintro (⟨x,z,h1,h2⟩|⟨x,z,h1,h2⟩)
    · refine ⟨(x+a*r,0,z),(image_iff _ _ _).mpr ⟨x+a*r,by simp,?_⟩,
        (image_iff _ _ _).mpr ⟨x+a*r,by simp,?_⟩⟩
      · simpa using h1
      · dsimp only
        rw [show x+a*r-a*R=x-a*(R-r) by ring]
        exact h2
    · refine ⟨(a*r-x,0,z),(image_iff _ _ _).mpr ⟨a*r-x,by simp,?_⟩,
        (image_iff _ _ _).mpr ⟨x-a*r,by dsimp; ring,?_⟩⟩
      · dsimp only
        rw [show a*r-x-a*r = -x by ring, neg_sq]
        exact h1
      · dsimp only
        rw [show x-a*r-a*R=x-a*(R+r) by ring]
        exact h2

theorem intersection_iff {a h r : ℝ} (ha : 0 < a) (hh : 1 < h) (hr : 0 < r) :
    (image a r ∩ image a (h*r)).Nonempty ↔ (h-1)/(h+1) ≤ a ∧ a ≤ (h+1)/(h-1) := by
  have h₁ : 0 < h-1 := by linarith
  have h₂ : 0 < h+1 := by linarith
  have h₃ : 0 < h*r-r := by nlinarith
  have h₄ : 0 < h*r+r := by linarith
  have h₅ : r < h*r := by linarith
  rw [image_branches,circles_iff hr h₅ (mul_pos ha h₃),circles_iff hr h₅ (mul_pos ha h₄),
    div_le_iff₀ h₂,le_div_iff₀ h₁]
  have he₁ : (h*r-r ≤ a*(h*r-r)) ↔ 1 ≤ a := by
    simpa using (mul_le_mul_iff_left₀ h₃ (b:=1) (c:=a))
  have he₂ : (a*(h*r+r) ≤ h*r+r) ↔ a ≤ 1 := by
    simpa using (mul_le_mul_iff_left₀ h₄ (b:=a) (c:=1))
  have he₃ : (a*(h*r-r) ≤ h*r+r) ↔ a*(h-1) ≤ h+1 := by
    rw [← mul_le_mul_iff_left₀ hr (b:=a*(h-1)) (c:=h+1)]
    ring_nf
  have he₄ : (h*r-r ≤ a*(h*r+r)) ↔ h-1 ≤ a*(h+1) := by
    rw [← mul_le_mul_iff_left₀ hr (b:=h-1) (c:=a*(h+1))]
    ring_nf
  rw [he₁,he₂,he₃,he₄]
  constructor
  · rintro (⟨hl,hr'⟩|⟨hl,hr'⟩)
    · exact ⟨by nlinarith,hr'⟩
    · exact ⟨hl,by nlinarith⟩
  · rintro ⟨hl,hr'⟩
    exact (le_total 1 a).imp (fun h' => ⟨h',hr'⟩) (fun h' => ⟨hl,h'⟩)

def radial (a r : ℝ) (p : Point) :=
  (Real.sqrt (p.1^2+p.2.1^2)-a*r)^2+p.2.2^2

def body (a r : ℝ) := {p : Point | radial a r p ≤ r^2}

theorem inside {a r : ℝ} {p : Point} (h : radial a r p < r^2) :
    p ∈ interior (body a r) := by
  have hc : Continuous (radial a r) := by unfold radial; fun_prop
  exact interior_maximal (fun _ hx => le_of_lt hx)
    (isOpen_lt hc (continuous_const (y:=r^2))) h

theorem spindle_margin {r R a : ℝ} (hr : 0 < r) (hR : r < R) (ha : 0 < a)
    {p : Point} (hp : p ∈ body a r) :
    Real.sqrt (radial a R p) ≤ R-(1-a)*(R-r) := by
  change radial a r p ≤ _ at hp
  unfold radial at hp ⊢
  have hx : -r ≤ Real.sqrt (p.1^2+p.2.1^2)-a*r := by nlinarith [sq_nonneg p.2.2]
  rw [Real.sqrt_le_iff]
  refine ⟨by nlinarith,?_⟩
  have hk := mul_nonneg (mul_pos ha (sub_pos.mpr hR)).le (sub_nonneg.mpr hx)
  linarith

theorem spindle_containment {r R a : ℝ} (hr : 0 < r) (hR : r < R) (ha : 0 < a)
    (hu : a < 1) : body a r ⊆ interior (body a R) := by
  intro p hp
  apply inside
  have he := Real.sqrt_le_iff.mp (spindle_margin hr hR ha hp)
  have ht : R-(1-a)*(R-r) < R := sub_lt_self _ (mul_pos (by linarith) (by linarith))
  exact he.2.trans_lt (by nlinarith [he.1])

theorem sheet_formula (a r θ φ : ℝ) :
    let q := a*r+r*Real.cos θ
    radial a r (chart a r θ φ) = if q < 0 then r^2+4*a*r*q else r^2 := by
  let q := a*r+r*Real.cos θ
  have he := (polar_iff q _ _).mp ⟨φ,rfl,rfl⟩
  change radial _ _ _ = if q < 0 then _ else _
  change (Real.sqrt ((q*Real.cos φ)^2+(q*Real.sin φ)^2)-a*r)^2+
    (r*Real.sin θ)^2 = _
  rw [he,Real.sqrt_sq_eq_abs]
  split
  · rename_i h
    rw [abs_of_neg h]
    unfold q
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ
  · rename_i h
    rw [abs_of_nonneg (le_of_not_gt h)]
    unfold q
    linear_combination r^2 * Real.sin_sq_add_cos_sq θ

theorem negative_sheet {a r θ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hn : a*r+r*Real.cos θ < 0) (φ : ℝ) : chart a r θ φ ∈ interior (body a r) := by
  apply inside
  simp only [sheet_formula,hn,ite_true]
  linarith [mul_neg_of_pos_of_neg (show 0 < 4*a*r by positivity) hn]

theorem image_in_body {a r : ℝ} (ha : 0 < a) (hr : 0 < r) : image a r ⊆ body a r := by
  rintro _ ⟨θ,φ,rfl⟩
  by_cases hn : a*r+r*Real.cos θ < 0
  · exact interior_subset (negative_sheet ha hr hn φ)
  · change radial _ _ _ ≤ _
    simp [sheet_formula,hn]

theorem horn_intersection {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    image 1 r ∩ image 1 R = {0} := by
  ext p
  rw [Set.mem_inter_iff,image_iff,image_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u,hu,h1⟩,⟨v,hv,h2⟩⟩
    have he : u^2 = v^2 := hu.symm.trans hv
    have hs : u*r = v*R := by linarith
    have hz : u = 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
      · exact (mul_eq_zero.mp (show u*(r-R) = 0 by rw [h] at hs ⊢; linarith)).resolve_right
          (by linarith)
      · exact (mul_eq_zero.mp (show u*(r+R) = 0 by rw [h] at hs ⊢; linarith)).resolve_right
          (by linarith)
    rw [hz] at hu h1
    ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
      nlinarith [sq_nonneg p.1,sq_nonneg p.2.1]
  · rintro rfl
    exact ⟨⟨0,by simp,by simp⟩,⟨0,by simp,by simp⟩⟩

end TriOctagon.Toroid
