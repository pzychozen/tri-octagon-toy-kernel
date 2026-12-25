module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Six-ring phase response, cell multiplier −1

Native Response Geometry §10. All coordinates below are real linearized
phase perturbations. The background has radii (1−t,1,1+t). The two cells
have opposite perturbations, so the wraparound entries have a minus sign.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.Response

abbrev Vec := ℝ × ℝ × ℝ

def g (t : ℝ) := (1 - t^2)/4

/-- Phase prestage R⁻¹ Hᵣ(−1) R written with weighted differences. -/
def weighted (t : ℝ) (v : Vec) : Vec :=
  let (x,y,z) := v
  (x + g t / (1-t) * ((y-x) - (1+t)*(z+x)),
   y + g t * ((1-t)*(x-y) + (1+t)*(z-y)),
   z + g t / (1+t) * ((y-z) - (1-t)*(x+z)))

/-- Cancel the nonzero radii before multiplying the stages. -/
def pre (t : ℝ) (v : Vec) : Vec :=
  let (x,y,z) := v
  (x + (1+t)/4 * ((y-x) - (1+t)*(z+x)),
   y + (1-t^2)/4 * ((1-t)*(x-y) + (1+t)*(z-y)),
   z + (1-t)/4 * ((y-z) - (1-t)*(x+z)))

theorem cancel_radii {t : ℝ} (ha : -1 < t) (hb : t < 1) (v : Vec) :
    weighted t v = pre t v := by
  have h₀ : g t / (1-t) = (1+t)/4 := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    unfold g
    ring
  have h₂ : g t / (1+t) = (1-t)/4 := by
    rw [div_eq_iff (by linarith : 1+t ≠ 0)]
    unfold g
    ring
  simp only [weighted, pre, h₀, h₂]
  rfl

/-- Synchronizer I + ℓD(−1) at ℓ = 3λ. -/
def kick (l : ℝ) (v : Vec) : Vec :=
  let (x,y,z) := v
  (x + l*(-2*x + y - z), y + l*(x - 2*y + z), z + l*(-x + y - 2*z))

def block (t d : ℝ) (v : Vec) := kick (1+d) (pre t v)

def coefficient (t : ℝ) (v : Vec) :=
  t^2 / 4 * ((1+t)*v.1 + 2*v.2.1 + (1-t)*v.2.2)

def line (c : ℝ) : Vec := (c,-c,c)

theorem rank_one_formula (t : ℝ) (v : Vec) :
    block t 0 v = line (coefficient t v) := by
  simp only [block, pre, kick, coefficient, line, Prod.ext_iff]
  exact ⟨by ring, by ring, by ring⟩

theorem line_killed (t c : ℝ) : block t 0 (line c) = (0,0,0) := by
  rw [rank_one_formula, show coefficient t (line c) = 0 by unfold coefficient line; dsimp; ring]
  simp [line]

theorem square_zero (t : ℝ) (v : Vec) : block t 0 (block t 0 v) = (0,0,0) := by
  rw [rank_one_formula t v, line_killed]

theorem image_line {t : ℝ} (ht : t ≠ 0) (y : Vec) :
    (∃ v, block t 0 v = y) ↔ ∃ c, line c = y := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_, (rank_one_formula t v).symm⟩
  · rintro ⟨c,rfl⟩
    refine ⟨(0, 2*c/t^2, 0), ?_⟩
    rw [rank_one_formula]
    congr 1
    simp only [coefficient, mul_zero, zero_add, add_zero]
    calc
      _ = 2*c/t^2 * t^2 / 2 := by ring
      _ = c := by rw [div_mul_cancel₀ _ (pow_ne_zero _ ht)]; ring

theorem nonzero_response {t : ℝ} (ht : t ≠ 0) :
    block t 0 (0,1,0) ≠ (0,0,0) := by
  rw [rank_one_formula]
  intro h
  have hx := congrArg Prod.fst h
  simp [line, coefficient, ht] at hx

/-- A positive inner product making the response self-adjoint would give
⟨Jv,Jv⟩ = ⟨v,J²v⟩ = 0 even for a nonzero response. -/
theorem no_positive_metric {t : ℝ} (ht : t ≠ 0)
    (pair : Vec → Vec → ℝ) (hz : ∀ x, pair x (0,0,0) = 0)
    (hp : ∀ x, x ≠ (0,0,0) → 0 < pair x x) :
    ¬ (∀ x y, pair (block t 0 x) y = pair x (block t 0 y)) := by
  intro he
  have h := hp _ (nonzero_response ht)
  rw [he, square_zero, hz] at h
  exact lt_irrefl _ h

/-- Determinant of ξI minus the map, using its three columns. -/
def characteristic (f : Vec → Vec) (ξ : ℝ) :=
  let (a,b,c) := f (1,0,0)
  let (d,e,h) := f (0,1,0)
  let (k,l,m) := f (0,0,1)
  (ξ-a)*((ξ-e)*(ξ-m)-l*h) - d*(b*(ξ-m)+l*c) - k*(b*h+(ξ-e)*c)

def cubic (T B D x : ℝ) := x^3 - T*x^2 + B*x - D
def traceCoeff (u : ℝ) := -3*u/2
def middle (v u : ℝ) := -3*u*(8 + u*(10*v^2+v-3))/16
def constantCoeff (v u : ℝ) := u^2*(4*v^2*u+3)*(9-v)/16

set_option maxHeartbeats 2000000 in
theorem characteristic_formula (t d ξ : ℝ) :
    characteristic (block t d) ξ =
      cubic (-3*d/2) (-3*d*(8*t^4+d*(10*t^4+t^2-3))/16)
        (d^2*t^4*(4*d+3)*(9-t^2)/16) ξ := by
  simp only [characteristic, block, kick, pre, cubic]
  ring

theorem scaled_formula (t u w : ℝ) :
    characteristic (block t (u*t^4)) (t^4*w) =
      t^12 * cubic (traceCoeff u) (middle (t^2) u) (constantCoeff (t^2) u) w := by
  rw [characteristic_formula]
  unfold cubic traceCoeff middle constantCoeff
  ring

def discriminant (T B D : ℝ) :=
  T^2*B^2 - 4*B^3 - 4*T^3*D - 27*D^2 + 18*T*B*D

theorem depressed_form (T B D : ℝ) :
    discriminant T B D = -4*(B - T^2/3)^3 - 27*(-2*T^3/27 + T*B/3 - D)^2 := by
  unfold discriminant
  ring

def A₁ (v : ℝ) := 1884*v^2 + 552*v - 708
def A₂ (v : ℝ) := 2304*v^4 + 1464*v^3 - 2052*v^2 + 240*v - 36
def A₃ (v : ℝ) := 936*v^6 + 972*v^5 - 1482*v^4 + 329*v^3 - 60*v^2 + 9*v
def factor (v u : ℝ) := 512 + A₁ v * u + A₂ v * u^2 + A₃ v * u^3
def disc (v u : ℝ) := discriminant (traceCoeff u) (middle v u) (constantCoeff v u)

theorem discriminant_factor (v u : ℝ) :
    disc v u = 27/1024 * u^3 * factor v u := by
  unfold disc discriminant traceCoeff middle constantCoeff factor A₁ A₂ A₃
  ring

/-! ## The second zero on the observer's scaled interval -/

def RadiusRange (v : ℝ) := 0 ≤ v ∧ v ≤ 1/400

theorem radius_range {t : ℝ} (lo : 1/1000 ≤ t) (hi : t ≤ 1/20) : RadiusRange (t^2) := by
  exact ⟨sq_nonneg _, by nlinarith⟩

theorem factor_bounds {v : ℝ} (h : RadiusRange v) :
    -708 ≤ A₁ v ∧ A₁ v < -706 ∧ -37 < A₂ v ∧ A₂ v < -35 ∧
    -(24/1000) < A₃ v ∧ A₃ v < 24/1000 := by
  obtain ⟨lo,hi⟩ := h
  have h₂ := pow_le_pow_left₀ lo hi 2
  have h₃ := pow_le_pow_left₀ lo hi 3
  have h₄ := pow_le_pow_left₀ lo hi 4
  have h₅ := pow_le_pow_left₀ lo hi 5
  have h₆ := pow_le_pow_left₀ lo hi 6
  unfold A₁ A₂ A₃
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith [sq_nonneg v, pow_nonneg lo 3, pow_nonneg lo 4, pow_nonneg lo 5, pow_nonneg lo 6]

theorem endpoint_signs {v : ℝ} (h : RadiusRange v) :
    0 < factor v (1/2) ∧ factor v 1 < 0 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := factor_bounds h
  unfold factor
  constructor <;> linarith

theorem slope_bound {v x y : ℝ} (h : RadiusRange v)
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    A₁ v + A₂ v * (x+y) + A₃ v * (x^2 + x*y + y^2) < -631 := by
  obtain ⟨_,ha,hb,hc,_,hd⟩ := factor_bounds h
  obtain ⟨hx₀,hx₁⟩ := hx
  obtain ⟨hy₀,hy₁⟩ := hy
  have hxy : 0 ≤ x^2 + x*y + y^2 := by nlinarith [sq_nonneg (x+y)]
  have hxy' : x^2 + x*y + y^2 ≤ 3 := by
    have h₁ : x^2 ≤ 1 := by nlinarith
    have h₂ : y^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x-y)]
  have h₂ := mul_le_mul_of_nonpos_left (show -2 ≤ x+y by linarith) (show A₂ v ≤ 0 by linarith)
  have h₃ := mul_le_mul_of_nonneg_right hd.le hxy
  linarith

theorem decreasing {v : ℝ} (h : RadiusRange v) :
    StrictAntiOn (factor v) (Set.Icc (-1) 1) := by
  intro x hx y hy hxy
  have hs := slope_bound h hx hy
  rw [← sub_neg]
  have hn : A₁ v + A₂ v * (x+y) + A₃ v * (x^2 + x*y + y^2) < 0 := by linarith
  calc
    _ = (y-x) * (A₁ v + A₂ v * (x+y) + A₃ v * (x^2 + x*y + y^2)) := by
      unfold factor
      ring
    _ < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hn

theorem unique_crossing {v : ℝ} (h : RadiusRange v) :
    ∃! u : ℝ, u ∈ Set.Ioo (1/2 : ℝ) 1 ∧ factor v u = 0 := by
  have hc : Continuous (factor v) := by
    unfold factor
    exact ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2))).add (continuous_const.mul (continuous_id.pow 3))
  obtain ⟨ha,hb⟩ := endpoint_signs h
  obtain ⟨u,⟨lo,hi⟩,hu⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)/2 ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (factor v 1) (factor v (1/2)) from ⟨hb.le,ha.le⟩)
  refine ⟨u, ⟨⟨lt_of_le_of_ne lo ?_, lt_of_le_of_ne hi ?_⟩, hu⟩, ?_⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith
  · rintro y ⟨⟨hlo,hhi⟩,hy⟩
    exact (decreasing h).injOn ⟨by linarith, hhi.le⟩ ⟨by linarith, hi⟩ (hy.trans hu.symm)

theorem sign_window {v : ℝ} (h : RadiusRange v) {c : ℝ}
    (hc : c ∈ Set.Ioo (1/2 : ℝ) 1) (hz : factor v c = 0)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    (disc v u < 0 ↔ u < 0 ∨ c < u) ∧
    (disc v u = 0 ↔ u = 0 ∨ u = c) ∧
    (0 < disc v u ↔ 0 < u ∧ u < c) := by
  have hc' : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc.1], hc.2.le⟩
  have hpos : 0 < c := by linarith [hc.1]
  rw [discriminant_factor]
  rcases lt_trichotomy u c with hlo | rfl | hhi
  · have hf : 0 < factor v u := hz ▸ decreasing h hu hc' hlo
    rcases lt_trichotomy u 0 with hneg | rfl | hp
    · have hcub : u^3 < 0 := by
        rw [show u^3 = u^2*u by ring]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hneg.ne) hneg
      have hd := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by norm_num : (0:ℝ) < 27/1024) hcub) hf
      simp [hd, hd.ne, hd.not_gt, hneg, hneg.ne, hneg.not_gt, hlo.ne]
    · simp [hpos.le]
    · have hd : 0 < 27/1024 * u^3 * factor v u := by positivity
      simp [hd, hd.ne', hd.not_gt, hp, hp.ne', hp.not_gt, hlo, hlo.ne, hlo.not_gt]
  · simp [hz, hpos.not_gt]
  · have hf : factor v u < 0 := hz ▸ decreasing h hc' hu hhi
    have hp := hpos.trans hhi
    have hd := mul_neg_of_pos_of_neg (by positivity : 0 < 27/1024 * u^3) hf
    simp [hd, hd.ne, hd.not_gt, hhi, hhi.ne', hhi.not_gt, hp.ne']

theorem bracket_fixed {u : ℝ} (hu : u ∈ Set.Ioo (1/2 : ℝ) 1)
    (hz : factor ((1/1000)^2) u = 0) : 698365/1000000 < u ∧ u < 698366/1000000 := by
  have h := decreasing (radius_range (t := 1/1000) le_rfl (by norm_num))
  have hu' : u ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.le⟩
  have ha : 0 < factor ((1/1000)^2) (698365/1000000) := by norm_num [factor,A₁,A₂,A₃]
  have hb : factor ((1/1000)^2) (698366/1000000) < 0 := by norm_num [factor,A₁,A₂,A₃]
  constructor
  · by_contra! hle
    have := h.antitoneOn hu' (by norm_num) hle
    linarith
  · by_contra! hle
    have := h.antitoneOn (by norm_num) hu' hle
    linarith

end TriOctagon.Response
