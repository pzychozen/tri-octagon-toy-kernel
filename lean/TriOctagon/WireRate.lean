module

public import TriOctagon.NativeRim

/-!
# GM06 C17. The moving tangent and inverse-distance kernel

At each fixed source point the displacement follows a radius-a circle.
The projection is onto its rotating unit tangent.
-/

@[expose] public section
noncomputable section
namespace TriOctagon.WireRate

open Stores MomentLaw Forces NewtonKernel NativeRim Real

def T (θ : ℝ) : V := ![cos θ,0,-sin θ]
def X (a : ℝ) (q : V) (θ : ℝ) := q + a • ray θ

theorem unitT (θ : ℝ) : dot (T θ) (T θ) = 1 := by
  simp [T,dot]
  nlinarith [sin_sq_add_cos_sq θ]

theorem ray_rate (θ : ℝ) : HasDerivAt ray (T θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_sin θ
  · exact hasDerivAt_const θ (0:ℝ)
  · exact hasDerivAt_cos θ

theorem tangent_rate (θ : ℝ) : HasDerivAt T (-ray θ) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hasDerivAt_cos θ
  · simpa [T,ray] using hasDerivAt_const θ (0:ℝ)
  · exact (hasDerivAt_sin θ).fun_neg

theorem velocity (a : ℝ) (q : V) (θ : ℝ) : HasDerivAt (X a q) (a • T θ) θ :=
  ((ray_rate θ).const_smul a).const_add q

def K (a : ℝ) (q : V) (θ : ℝ) := 1/magnitude (X a q θ)
def D (a : ℝ) (q : V) (θ : ℝ) := a * grad (X a q θ) (T θ)
def E (a : ℝ) (q : V) (θ : ℝ) :=
  a^2 * hess (X a q θ) (T θ) (T θ) - a * grad (X a q θ) (ray θ)

variable {a θ : ℝ} {q : V}

theorem K_rate (hp : 0 < magnitude (X a q θ)) : HasDerivAt (K a q) (D a q θ) θ := by
  have he : dot (X a q θ) (a • T θ) = a*dot (X a q θ) (T θ) := by
    simp only [dot,Pi.smul_apply,smul_eq_mul]
    ring
  unfold K
  convert newton_rate (velocity a q θ) hp using 1
  rw [D,grad,grad,he]
  ring

theorem D_rate (hp : 0 < magnitude (X a q θ)) : HasDerivAt (D a q) (E a q θ) θ := by
  have hl := (dot_rate (velocity a q θ) (tangent_rate θ)).fun_neg
  have hr := inverse_rate 3 (by decide) (velocity a q θ) hp
  convert (hl.mul hr).const_mul a using 1
  · rfl
  have he : dot (X a q θ) (a • T θ) = a*dot (X a q θ) (T θ) := by
    simp only [dot,Pi.smul_apply,smul_eq_mul]
    ring
  have hw : dot (X a q θ) (-ray θ) = -dot (X a q θ) (ray θ) := by
    simp only [dot,Pi.neg_apply]
    ring
  rw [dot_scale,he,hw]
  norm_num [E,hess,grad]
  ring

def trace (a : ℝ) (q u : V) (θ : ℝ) := K a q θ * dot u (T θ)
def slope (a : ℝ) (q u : V) (θ : ℝ) := D a q θ*dot u (T θ) - K a q θ*dot u (ray θ)
def curve (a : ℝ) (q u : V) (θ : ℝ) :=
  E a q θ*dot u (T θ) - 2*D a q θ*dot u (ray θ) - K a q θ*dot u (T θ)

theorem slopes (hp : 0 < magnitude (X a q θ)) (u : V) :
    HasDerivAt (trace a q u) (slope a q u θ) θ ∧
    HasDerivAt (slope a q u) (curve a q u θ) θ := by
  have he : dot u (-ray θ) = -dot u (ray θ) := by simp [dot]; ring
  have ht := fixed_rate u (tangent_rate θ)
  rw [he] at ht
  constructor
  · convert (K_rate hp).mul ht using 1
    · rfl
    unfold slope
    ring
  · convert ((D_rate hp).mul ht).sub ((K_rate hp).mul (fixed_rate u (ray_rate θ))) using 1
    · rfl
    simp only [curve]
    ring

theorem gradient_bound {x v : V} (hx : 0 < magnitude x) (hv : dot v v = 1) :
    |grad x v| ≤ 1/magnitude x^2 := by
  have h := project (unit_sq hx) v
  rw [magnitude, hv, sqrt_one] at h
  have he : grad x v = -dot (unit x) v / magnitude x^2 := by
    rw [grad,invR,unit,dot_scale]
    field_simp
  rw [he,abs_div,abs_neg,abs_of_pos (by positivity : 0 < magnitude x^2)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem hessian_bound {x v : V} (hx : 0 < magnitude x) (hv : dot v v = 1) :
    |hess x v v| ≤ 2/magnitude x^3 := by
  have h := project (unit_sq hx) v
  rw [magnitude, hv, sqrt_one] at h
  have he : hess x v v = (3*dot (unit x) v ^2-1) / magnitude x^3 := by
    rw [hess,invR,invR,unit,dot_scale,hv]
    field_simp
  rw [he,abs_div,abs_of_pos (by positivity : 0 < magnitude x^3)]
  have hw := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hw
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith [sq_nonneg (dot (unit x) v)],
    by linarith⟩) (by positivity)

def limit (a δ : ℝ) := 2*a^2/δ^3+3*a/δ^2+1/δ

theorem bounds {δ : ℝ} {u : V} (ha : 0 < a) (hd : 0 < δ) (hu : dot u u = 1)
    (hs : δ ≤ magnitude (X a q θ)) :
    |slope a q u θ| ≤ a/δ^2 + 1/δ ∧
    |curve a q u θ| ≤ limit a δ := by
  have hx := hd.trans_le hs
  have hk : |K a q θ| ≤ 1/δ := by
    rw [K,abs_of_pos (by positivity : 0 < 1/magnitude (X a q θ))]
    exact one_div_le_one_div_of_le hd hs
  have hg (v : V) (hv : dot v v = 1) : |grad (X a q θ) v| ≤ 1/δ^2 :=
    (gradient_bound hx hv).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le hs _))
  have hD : |D a q θ| ≤ a/δ^2 := by
    rw [D,abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (hg _ (unitT θ)) ha.le).trans_eq (by ring)
  have hE : |E a q θ| ≤ 2*a^2/δ^3 + a/δ^2 := by
    have hh := (hessian_bound hx (unitT θ)).trans
      (div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) le_rfl (show 0 < δ^3 by positivity)
        (pow_le_pow_left₀ hd.le hs _))
    rw [E]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos (pow_pos ha 2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hh (sq_nonneg a))
      (mul_le_mul_of_nonneg_left (hg _ (speed θ)) ha.le)).trans_eq (by ring)
  have h (v : V) (hv : dot v v = 1) (c : ℝ) : |c*dot u v| ≤ |c| := by
    have he := project hu v
    rw [magnitude,hv,sqrt_one] at he
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) he
  constructor
  · exact (abs_sub _ _).trans (add_le_add ((h _ (unitT θ) _).trans hD)
      ((h _ (speed θ) _).trans hk))
  · rw [curve,limit]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    have ht := h _ (speed θ) (2*D a q θ)
    rw [abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
    rw [show 3*a/δ^2 = 3*(a/δ^2) by ring]
    linarith [(h _ (unitT θ) _).trans hE,(h _ (unitT θ) _).trans hk]

end TriOctagon.WireRate
