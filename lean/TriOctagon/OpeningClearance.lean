module

public import TriOctagon.Arc

/-! Conservative separation from each individual central opening, for
either hand. Coordinates use a horizontal complex number and real height. -/
@[expose] public section
noncomputable section
namespace TriOctagon.Opening
open Symmetry Bearings

abbrev Pt := ℂ × ℝ
def a := (1-Real.sqrt 2/2)/2
def h := (Real.sqrt 2-1)/2
def r := Real.sqrt 3/6
def K := Real.sqrt 3/12+Real.sqrt 6/4
def R := Real.sqrt 7*K/(2+Real.sqrt 3)
def L := Real.sqrt 34/5
def gap := K-L*R-3/50

def dist (p q : Pt) := Real.sqrt (‖p.1-q.1‖^2+(p.2-q.2)^2)
def sep (p : Pt) := ‖p.1‖-3/5*|p.2|

private theorem roots :
    (1.4142 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4143) ∧
    (1.7320 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321) ∧
    (2.4494 < Real.sqrt 6 ∧ Real.sqrt 6 < 2.4495) ∧
    (2.6457 < Real.sqrt 7 ∧ Real.sqrt 7 < 2.6458) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    first | rw [Real.lt_sqrt (by norm_num)]; norm_num
          | rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num

theorem radius_limits : 0.756 < K ∧ 0 < R ∧ R < 0.537 ∧ 0 < L ∧ L < 1.167 := by
  have hk : 0.756 < K ∧ K < 45403/60000 := by
    unfold K
    constructor <;> linarith [roots.2.1.1,roots.2.1.2,roots.2.2.1.1,roots.2.2.1.2]
  refine ⟨hk.1,by unfold R K; positivity,?_,by unfold L; positivity,?_⟩
  · rw [R,div_lt_iff₀ (by positivity)]
    have hh := mul_le_mul roots.2.2.2.2.le hk.2.le (by unfold K; positivity) (by norm_num)
    linarith [roots.2.1.1]
  · unfold L
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 34 by norm_num)]

theorem certified_ratio : 297/5000 < (23107/389000:ℝ) ∧ 23107/389000 < gap/L := by
  obtain ⟨hk,hr,hr',hl,hl'⟩ := radius_limits
  refine ⟨by norm_num,?_⟩
  rw [lt_div_iff₀ hl,gap]
  linarith [mul_le_mul hl'.le hr'.le hr.le (by norm_num)]

theorem cauchy (x y : ℝ) : x+3/5*y ≤ L*Real.sqrt (x^2+y^2) := by
  have hl : L^2 = 34/25 := by
    rw [L,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (x+3/5*y)^2 ≤ (L*Real.sqrt (x^2+y^2))^2 := by
    rw [mul_pow,hl,Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (3/5*x-y)]
  have hh : 0 ≤ L*Real.sqrt (x^2+y^2) := by unfold L; positivity
  nlinarith

theorem separator_bound (p q : Pt) : sep p-sep q ≤ L*dist p q := by
  have hc := cauchy ‖p.1-q.1‖ |p.2-q.2|
  rw [sq_abs] at hc
  have he := abs_sub_abs_le_abs_sub q.2 p.2
  rw [abs_sub_comm] at he
  unfold sep dist
  linarith [norm_sub_norm_le p.1 q.1]

def circle (φ θ : ℝ) : Pt := (((K+R*Real.cos θ:ℝ):ℂ)*rotor φ,R*Real.sin θ)

theorem carrier_gap (φ θ : ℝ) : K-L*R ≤ sep (circle φ θ) := by
  obtain ⟨hk,hr,hr',_,_⟩ := radius_limits
  have hx : 0 < K+R*Real.cos θ := by nlinarith [Real.neg_one_le_cos θ]
  have hc := cauchy (-Real.cos θ) |Real.sin θ|
  rw [neg_sq,sq_abs,add_comm (Real.cos θ ^ 2),Real.sin_sq_add_cos_sq,Real.sqrt_one,mul_one] at hc
  simp only [sep,circle,norm_mul,rotor_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hx,abs_mul,abs_of_pos hr]
  linarith [mul_le_mul_of_nonneg_right hc hr.le]

def sign (upper : Bool) : ℝ := if upper then 1 else -1
def pose (upper : Bool) (t : ℝ) : ℂ := if upper then 1 else ⟨1,-t/r⟩
def vertex (upper : Bool) (t φ ρ z : ℝ) : Pt :=
  (pose upper t * ρ * rotor φ,sign upper*z)

theorem gain {t : ℝ} (ht : |t| ≤ h) (upper : Bool) :
    ‖pose upper t‖ ≤ 1.231 := by
  cases upper
  · have hr : 0 < r := by unfold r; positivity
    have hr' : r^2 = 1/12 := by
      rw [r,div_pow,Real.sq_sqrt (by norm_num)]; norm_num
    have hs : t^2 ≤ h^2 := by nlinarith [sq_abs t,abs_nonneg t]
    have hh : h ≤ 0.20715 := by unfold h; linarith [roots.1.2]
    have hl : 0 ≤ h := (abs_nonneg _).trans ht
    have ht' : t^2 ≤ 0.20715^2 := by nlinarith
    have h2 : ‖pose false t‖^2 ≤ 1.231^2 := by
      rw [Complex.sq_norm,pose,ite_eq_right (by decide),Complex.normSq_mk]
      field_simp
      nlinarith
    nlinarith
  · norm_num [pose]

def cap (upper : Bool) : Set Pt := {p | ‖p.1‖-3/5*sign upper*p.2 ≤ 3/50}

theorem cap_convex (upper : Bool) : Convex ℝ (cap upper) := by
  intro p hp q hq s t hs ht he
  change ‖p.1‖-3/5*sign upper*p.2 ≤ 3/50 at hp
  change ‖q.1‖-3/5*sign upper*q.2 ≤ 3/50 at hq
  change ‖s • p.1+t • q.1‖-3/5*sign upper*(s*p.2+t*q.2) ≤ 3/50
  have hx := norm_add_le (s • p.1) (t • q.1)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs,
    abs_of_nonneg ht] at hx
  linarith [mul_le_mul_of_nonneg_left hp hs,mul_le_mul_of_nonneg_left hq ht]

theorem vertex_cap {t : ℝ} (ht : |t| ≤ h) (upper : Bool) (φ : ℝ) {ρ z : ℝ}
    (hv : (ρ = a ∧ z = h) ∨ (ρ = r ∧ z = 1/2)) :
    vertex upper t φ ρ z ∈ cap upper := by
  have hs : sign upper*sign upper = 1 := by cases upper <;> norm_num [sign]
  have hx : 0 ≤ ρ := by
    rcases hv with ⟨rfl,_⟩|⟨rfl,_⟩
    · unfold a; linarith [roots.1.2]
    · unfold r; positivity
  simp only [cap,Set.mem_ofPred_eq,vertex,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hx,rotor_norm,mul_one]
  rw [show 3/5*sign upper*(sign upper*z) = 3/5*z by linear_combination 3/5*z*hs]
  have hh := mul_le_mul_of_nonneg_right (gain ht upper) hx
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold a h at *
    linarith [roots.1.1]
  · unfold r at *
    linarith [roots.2.1.2]

def boundary (upper : Bool) (t α β γ : ℝ) : Set Pt :=
  segment ℝ (vertex upper t α r (1/2)) (vertex upper t β a h) ∪
  segment ℝ (vertex upper t β a h) (vertex upper t γ r (1/2))

theorem hull_envelope {t : ℝ} (ht : |t| ≤ h) (upper : Bool) (α β γ : ℝ) {q : Pt}
    (hq : q ∈ convexHull ℝ (boundary upper t α β γ)) : sep q ≤ 3/50 := by
  have hv := cap_convex upper
  have ha (φ : ℝ) := vertex_cap ht upper φ (ρ:=r) (z:=1/2) (Or.inr ⟨rfl,rfl⟩)
  have hb := vertex_cap ht upper β (ρ:=a) (z:=h) (Or.inl ⟨rfl,rfl⟩)
  have hc : boundary upper t α β γ ⊆ cap upper :=
    Set.union_subset (hv.segment_subset (ha α) hb) (hv.segment_subset hb (ha γ))
  have hh := convexHull_min hc hv hq
  change ‖q.1‖-3/5*sign upper*q.2 ≤ 3/50 at hh
  unfold sep
  cases upper <;> norm_num [sign] at hh <;> linarith [le_abs_self q.2,neg_le_abs q.2]

theorem physical_dist {w : ℝ} (hw : 0 < w) (p q : Pt) :
    dist (w • p) (w • q) = w*dist p q := by
  change Real.sqrt (‖w • p.1-w • q.1‖^2 + (w*p.2-w*q.2)^2) = w*dist p q
  rw [← smul_sub,← mul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hw,
    mul_pow,mul_pow,← mul_add,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hw.le]
  rfl

theorem pointwise {w t : ℝ} (hw : 0 < w) (ht : |t| ≤ h) (upper : Bool)
    (α β γ φ θ : ℝ) {q : Pt} (hq : q ∈ convexHull ℝ (boundary upper t α β γ)) :
    w*(gap/L) ≤ dist (w • circle φ θ) (w • q) := by
  rw [physical_dist hw]
  apply mul_le_mul_of_nonneg_left _ hw.le
  rw [div_le_iff₀ radius_limits.2.2.2.1]
  unfold gap
  linarith [carrier_gap φ θ,hull_envelope ht upper α β γ hq,separator_bound (circle φ θ) q]

def separation (w φ : ℝ) (S : Set Pt) :=
  sInf {d | ∃ θ, ∃ q ∈ S, d = dist (w • circle φ θ) (w • q)}

theorem opening_clearance {w t : ℝ} (hw : 0 < w) (ht : |t| ≤ h) (upper : Bool)
    (α β γ φ : ℝ) :
    let G := boundary upper t α β γ
    297/5000*w < 23107/389000*w ∧ 23107/389000*w < w*(gap/L) ∧
    w*(gap/L) ≤ separation w φ (convexHull ℝ G) ∧
    w*(gap/L) ≤ separation w φ G := by
  let G := boundary upper t α β γ
  have hG : G.Nonempty := ⟨_,Or.inl (left_mem_segment ℝ _ _)⟩
  have he (S : Set Pt) (hs : S.Nonempty) (hh : S ⊆ convexHull ℝ G) :
      w*(gap/L) ≤ separation w φ S := by
    obtain ⟨q,hq⟩ := hs
    apply le_csInf
    · exact ⟨_,0,q,hq,rfl⟩
    · rintro _ ⟨θ,v,hv,rfl⟩
      exact pointwise hw ht upper α β γ φ θ (hh hv)
  exact ⟨mul_lt_mul_of_pos_right certified_ratio.1 hw,
    by rw [mul_comm w]; exact mul_lt_mul_of_pos_right certified_ratio.2 hw,
    he _ (hG.mono (subset_convexHull ℝ G)) (Set.Subset.refl _),
    he G hG (subset_convexHull ℝ G)⟩

end TriOctagon.Opening
