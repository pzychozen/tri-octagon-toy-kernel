module

public import TriOctagon.Embedding
public import TriOctagon.OpeningClearance
public import TriOctagon.Toroid
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Contact circles in the affine median planes of the registered finite
measurement triangles. Each index is that of the opposite panel. -/
@[expose] public section
noncomputable section
namespace TriOctagon.PairedGap
open Shell
open Opening (K R h sign)
def c := Real.sqrt 3/2
def d := 1-Real.sqrt 2/2
def r₀ := Real.sqrt 3/3
def a := K/(1+c)
def place (p : Panel) (r u z : ℝ) : Point :=
  (-r*(normal p).1 + u*(normal p).2.1,
    Real.sqrt 3/6-r*(normal p).2.1-u*(normal p).1,z)
def patch (p : Panel) (b : Bool) : Set Point :=
  {x | ∃ t u, t ∈ Set.Icc (0:ℝ) 1 ∧ |u| ≤ d*t/2 ∧
    x = place p (r₀-c*d*t) u (sign b*(h+d*t))}
def contact (p : Panel) (b : Bool) := place p a 0 (sign b*a)
def path (p : Panel) (θ : ℝ) := place p (K+R*Real.cos θ) 0 (R*Real.sin θ)
def trace (p : Panel) := Set.range (path p)
def candidate (B Z ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ b : Bool,
    (a-B)^2+(sign b*a-Z)^2 = ρ^2 ∧ (a-B)+sign b*c*(sign b*a-Z) = 0

theorem constants : K = r₀+c*h ∧ R = Real.sqrt 7/2*a := by
  have he : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  constructor
  · unfold K r₀ c h
    rw [he]
    ring
  · unfold R a c
    field_simp

theorem numeric : (0.756 < K ∧ K < 0.757) ∧ (0.866 < c ∧ c < 0.867) ∧
    (0.577 < r₀ ∧ r₀ < 0.578) ∧ 0.405 < a ∧ a < 0.406 := by
  have h3 : 1.732 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
    constructor
    · rw [Real.lt_sqrt (by norm_num)]; norm_num
    · rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have h6 : Real.sqrt 6 < 2.4495 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num
  have hk : K < 0.757 := by unfold K; linarith [h3.2]
  have hc : 0.866 < c ∧ c < 0.867 := by unfold c; constructor <;> linarith [h3.1,h3.2]
  have hp : 0 < 1+c := by linarith [hc.1]
  refine ⟨⟨Opening.radius_limits.1,hk⟩,hc,?_,?_,?_⟩
  · unfold r₀; constructor <;> linarith [h3.1,h3.2]
  · rw [a,lt_div_iff₀ hp]; unfold c; linarith [Opening.radius_limits.1,h3.2]
  · rw [a,div_lt_iff₀ hp]; linarith [hc.1]

theorem apos : 0 < a := by linarith [numeric.2.2.2.1]
theorem radius_pos : 0 < R := Opening.radius_limits.2.1
theorem inner_pos : 0 < K-R := by linarith [Opening.radius_limits.1,Opening.radius_limits.2.2.1]
theorem a_eq : a*(1+c) = K := div_mul_cancel₀ _ (by unfold c; positivity)
theorem radius_eq : R^2 = (1+c^2)*a^2 := by
  rw [constants.2,c,mul_pow,div_pow,div_pow,
    Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  ring

theorem median_unique (B Z ρ : ℝ) :
    candidate B Z ρ ↔ B = K ∧ Z = 0 ∧ ρ = R := by
  constructor
  · rintro ⟨hr,hc⟩
    obtain ⟨hu,h1⟩ := hc true
    have hl := (hc false).1
    norm_num [sign] at hu h1 hl
    have hz := (mul_eq_zero.mp (show a*Z = 0 by linarith)).resolve_left apos.ne'
    subst Z
    have hb : B = K := by linarith [a_eq]
    have he : a-B = -(a*c) := by linarith
    rw [he] at hu
    exact ⟨hb,rfl,by nlinarith [radius_eq,radius_pos]⟩
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨radius_pos,fun b => ?_⟩
    have he : a-K = -(a*c) := by linarith [a_eq]
    cases b <;> norm_num [sign,he,radius_eq] <;> constructor <;> ring

theorem trace_iff (p : Panel) (x : Point) :
    x ∈ trace p ↔ ∃ r z, (r-K)^2+z^2=R^2 ∧ x=place p r 0 z := by
  constructor
  · rintro ⟨θ,rfl⟩
    refine ⟨_,_,?_,rfl⟩
    rw [add_sub_cancel_left]
    linear_combination R^2*Real.sin_sq_add_cos_sq θ
  · rintro ⟨r,z,hr,rfl⟩
    obtain ⟨θ,hc,hs⟩ := (Toroid.polar_iff _ _ _).mpr hr
    exact ⟨θ,by rw [path,hc,hs,add_sub_cancel]⟩

theorem radial_positive {r z : ℝ} (he : (r-K)^2+z^2=R^2) : K-R ≤ r := by
  nlinarith [radius_pos,sq_nonneg z]

theorem projection (p : Panel) (r u z : ℝ) :
    dot (normal p) (place p r u z - axis) = -r := by
  simp [place,axis,dot,normal_horizontal]
  linear_combination -r * normal_unit p

theorem other_projection {p q : Panel} (hn : p ≠ q) (r z : ℝ) :
    dot (normal q) (place p r 0 z - axis) = r/2 := by
  have h := normal_pair p q hn
  simp [dot,normal_horizontal] at h
  simp [place,axis,dot,normal_horizontal]
  linear_combination -r * h

theorem median_interior (p : Panel) (b : Bool) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, |(0:ℝ)| < d*t/2 ∧
      contact p b = place p (r₀-c*d*t) 0 (sign b*(h+d*t)) := by
  have hd : 0 < d := by unfold d; linarith [sqrt2_bounds.2]
  have hh : h < a := by unfold h; linarith [sqrt2_bounds.2,numeric.2.2.2.1]
  let t := (a-h)/d
  have he : d*t = a-h := mul_div_cancel₀ _ hd.ne'
  have ht : 0 < t := div_pos (sub_pos.mpr hh) hd
  refine ⟨t,⟨ht,?_⟩,by rw [abs_zero]; positivity,?_⟩
  · unfold t
    rw [div_lt_one hd]
    unfold h d
    linarith [numeric.2.2.2.2]
  · rw [show r₀-c*d*t=a by linarith [a_eq,constants.1,congrArg (c*·) he],
        he,add_sub_cancel,contact]

theorem crossings (p q : Panel) (b : Bool) :
    trace p ∩ patch q b = if p = q then {contact p b} else ∅ := by
  ext x
  rw [Set.mem_inter_iff,trace_iff]
  constructor
  · rintro ⟨⟨r,z,he,rfl⟩,⟨t,u,⟨ht,ht'⟩,_,h⟩⟩
    have hs := congrArg (fun y => dot (normal q) (y-axis)) h
    rw [projection q] at hs
    by_cases hn : p = q
    · subst q
      rw [projection] at hs
      have hz := congrArg (fun y : Point => y.2.2) h
      change z = sign b*(Opening.h+d*t) at hz
      have ht0 : 0 < Opening.h := by unfold Opening.h; linarith [sqrt2_bounds.1]
      have hd : 0 < d := by unfold d; linarith [sqrt2_bounds.2]
      let y := Opening.h+d*t
      have hy : 0 < y := by unfold y; positivity
      have hr : r-K = -c*y := by unfold y; linarith [constants.1]
      have hz' : z^2 = y^2 := by cases b <;> simp [hz,sign,y]; ring
      rw [hr,hz',radius_eq,mul_pow,neg_sq] at he
      have hy' := (mul_eq_zero.mp (show (1+c^2)*(y^2-a^2) = 0 by linarith)).resolve_left
        (by positivity)
      have hf : y = a := by nlinarith [apos]
      have hr' : r = a := by rw [hf] at hr; linarith [a_eq]
      simp only [ite_true,Set.mem_singleton_iff,contact,hr',hz,show Opening.h+d*t = a from hf]
    · rw [other_projection hn] at hs
      have ht1 : d*t < 1/3 := by
        have hd : 0 < d := by unfold d; linarith [sqrt2_bounds.2]
        have hu : d < 1/3 := by unfold d; linarith [sqrt2_bounds.1]
        nlinarith
      have hr : c*(d*t) < r₀ := by
        have hc : 0 < c := by unfold c; positivity
        nlinarith [numeric.2.1.2,numeric.2.2.1.1]
      exfalso
      linarith [radial_positive he,inner_pos]
  · split
    · rename_i he
      subst q
      rintro rfl
      obtain ⟨t,⟨ht,hu⟩,hh,hx⟩ := median_interior p b
      have hc := (((median_unique K 0 R).mpr ⟨rfl,rfl,rfl⟩).2 b).1
      exact ⟨⟨a,sign b*a,by simpa using hc,rfl⟩,⟨t,0,⟨ht.le,hu.le⟩,hh.le,hx⟩⟩
    · simp

def outward (p : Panel) (b : Bool) : Point :=
  (-2*(normal p).1/Real.sqrt 7,-2*(normal p).2.1/Real.sqrt 7,
    sign b*Real.sqrt 3/Real.sqrt 7)

theorem outward_unit (p : Panel) (b : Bool) : dot (outward p b) (outward p b) = 1 := by
  have h1 : sign b^2 = 1 := by cases b <;> norm_num [sign]
  unfold outward dot
  dsimp only
  field_simp
  nlinarith [normal_unit p,Real.sq_sqrt (show 0 ≤ (7:ℝ) by norm_num),
    Real.sq_sqrt (show 0 ≤ (3:ℝ) by norm_num),congrArg (fun x => x*(Real.sqrt 3)^2) h1]

theorem path_velocity (p : Panel) (θ : ℝ) :
    HasDerivAt (path p) (R*Real.sin θ*(normal p).1,R*Real.sin θ*(normal p).2.1,
      R*Real.cos θ) θ := by
  have hr := ((Real.hasDerivAt_cos θ).const_mul R).const_add K
  have hx := (hr.neg.mul_const (normal p).1).add_const (0*(normal p).2.1)
  have hy := ((hr.mul_const (normal p).2.1).const_sub (Real.sqrt 3/6)).sub_const (0*(normal p).1)
  have hz := (Real.hasDerivAt_sin θ).const_mul R
  convert hx.prodMk (hy.prodMk hz) using 1
  · rfl
  simp

theorem crossing_tangent (p : Panel) (b : Bool) :
    ∃ θ : ℝ, path p θ = contact p b ∧
      HasDerivAt (path p) ((-(sign b)*R) • outward p b) θ := by
  have he := (((median_unique K 0 R).mpr ⟨rfl,rfl,rfl⟩).2 b).1
  rw [sub_zero] at he
  obtain ⟨θ,hc,hs⟩ := (Toroid.polar_iff _ _ _).mpr he
  refine ⟨θ,by rw [path,hs,hc,add_sub_cancel,contact],?_⟩
  have hh := path_velocity p θ
  rw [hs,hc] at hh
  convert hh using 1
  rw [show a-K = -(a*c) by linarith [a_eq],constants.2]
  cases b <;> simp [outward,sign,c,Prod.ext_iff] <;>
    refine ⟨?_,?_,?_⟩ <;> field_simp

theorem seam_clearance : 1/4 < R^2-(r₀-K)^2 := by
  have h1 : -0.18 ≤ r₀-K := by linarith [numeric.1.2,numeric.2.2.1.1]
  have h2 : r₀-K ≤ 0 := by linarith [numeric.1.1,numeric.2.2.1.2]
  nlinarith only [h1,h2,radius_eq,numeric.2.2.2.1,
    show c^2 = 3/4 by rw [c,div_pow,Real.sq_sqrt (by norm_num)]; norm_num,
    congrArg (fun x : ℝ => (1+x)*a^2)
      (show c^2 = 3/4 by rw [c,div_pow,Real.sq_sqrt (by norm_num)]; norm_num)]

theorem clear_surface (p : Panel) : Disjoint (trace p) surface := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨q,u,z,ho,hq⟩
  obtain ⟨r,t,he,hx'⟩ := (trace_iff p x).mp hx
  have ht : t = z := by
    have hh := congrArg (fun y : Point => y.2.2) (hx'.symm.trans hq)
    fin_cases q <;> exact hh
  have hp := panel_offset q u z
  rw [← hq,hx'] at hp
  by_cases hn : p = q
  · subst q
    rw [projection] at hp
    linarith [inner_pos,radial_positive he,Real.sqrt_nonneg 3]
  · rw [other_projection hn] at hp
    have hr : r = r₀ := by unfold r₀; linarith
    rw [hr,ht] at he
    obtain ⟨hl,hu⟩ := abs_le.mp ho.2.1
    nlinarith [seam_clearance]

theorem plane_obstruction (A B C D : ℝ)
    (he : ∀ p b, A*(contact p b).1 + B*(contact p b).2.1 + C*(contact p b).2.2 = D) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h0 := he 0 true
  have h1 := he 1 true
  have h2 := he 2 true
  have h3 := he 1 false
  norm_num [contact,place,normal,sign] at h0 h1 h2 h3
  have hl : 0 < Real.sqrt 3 := by positivity
  have hx := mul_pos apos hl
  exact ⟨(mul_eq_zero.mp (show A*(a*Real.sqrt 3) = 0 by linarith)).resolve_right hx.ne',
    (mul_eq_zero.mp (show B*a = 0 by linarith)).resolve_right apos.ne',
    (mul_eq_zero.mp (show C*a = 0 by linarith)).resolve_right apos.ne'⟩

theorem pairwise_clearance {p q : Panel} (hn : p ≠ q) {x y : Point}
    (hx : x ∈ trace p) (hy : y ∈ trace q) :
    0 < Real.sqrt 3*(K-R) ∧ Real.sqrt 3*(K-R) ≤ Real.sqrt (distanceSq x y) := by
  obtain ⟨r,z,he,rfl⟩ := (trace_iff p x).mp hx
  obtain ⟨s,w,hf,rfl⟩ := (trace_iff q y).mp hy
  have hp := normal_pair p q hn
  simp [dot,normal_horizontal] at hp
  have hd : distanceSq (place p r 0 z) (place q s 0 w) =
      r^2+s^2+r*s+(z-w)^2 := by
    simp [distanceSq,place]
    linear_combination r^2*normal_unit p + s^2*normal_unit q - 2*r*s*hp
  have hm := mul_pos (show 0 < Real.sqrt 3 by positivity) inner_pos
  refine ⟨hm,?_⟩
  have h1 := inner_pos.trans_le (radial_positive he)
  have h2 := inner_pos.trans_le (radial_positive hf)
  rw [hd,Real.le_sqrt hm.le (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith [radial_positive he,radial_positive hf,inner_pos,sq_nonneg (z-w)]

/-- The oriented unit direction used for the velocity is normal to
the entire finite measurement triangle, including its three edges. -/
theorem patch_plane {p : Panel} {b : Bool} {x : Point} (hx : x ∈ patch p b) :
    dot (outward p b) (x-axis) = 2*K/Real.sqrt 7 := by
  obtain ⟨t,u,_,_,rfl⟩ := hx
  have hh (v : Point) :
      dot (outward p b) v =
        (-2*dot (normal p) v + sign b*Real.sqrt 3*v.2.2)/Real.sqrt 7 := by
    simp only [outward,dot,normal_horizontal]
    ring
  rw [hh,projection,constants.1]
  cases b <;> simp [place,axis,c,sign] <;> ring

theorem transverse (p : Panel) (b : Bool) :
    ∃ θ : ℝ, path p θ = contact p b ∧
      dot (outward p b) (deriv (path p) θ) ≠ 0 := by
  obtain ⟨θ,hx,hv⟩ := crossing_tangent p b
  refine ⟨θ,hx,?_⟩
  rw [hv.deriv]
  have he (s : ℝ) (x : Point) : dot x (s • x) = s*dot x x := by
    simp [dot]
    ring
  rw [he,outward_unit,mul_one]
  cases b <;> simp [sign,radius_pos.ne']

end TriOctagon.PairedGap
